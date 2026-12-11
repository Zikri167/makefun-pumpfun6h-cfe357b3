import { runBot } from './vendor/makefun-bot.ts';
import type { BotState, Batch, OrderInput } from './vendor/makefun-bot.ts';

const LAMPORTS = 1000000000;
const TARGET_STAKE = 3;
const FIRST_BUY_SOL = 0.3;
const PYRAMID_ADD_SOL = 0.35;
const PYRAMID_MIN_RATIO = 0.85;
const EXPOSURE_MAX_SOL = 4;
const MAX_MAIN_POSITIONS = 4;
const MAX_ORDERS = 16;
const BUY_SLIPPAGE_BPS = 400;
const SELL_SLIPPAGE_BPS = 10000;
const PROBE_BUY_SOL = 0.015;
const PROBE_SLIPPAGE_BPS = 3000;
const PROBE_MIN_RQ_SOL = 15;
const PROBE_TARGET_COINS = 24;
const PROBE_PACE_SECONDS = 18000;
const EQUITY_FLOOR_SOL = 6.0;
const STOP_LOSS_RATIO = 0.8;
const TRAIL_ARM_RATIO = 1.08;
const TRAIL_DROP_RATIO = 0.75;
const TIME_STOP_SLOTS = 600;
const ENTRY_COOLDOWN_SLOTS = 300;
const MAX_ENTRIES_PER_COIN = 2;
const MIN_BUY_SOL = 0.01;

interface TapeTrade {
  slot: number;
  isBuy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface CoinInfo {
  tape: TapeTrade[];
  peakPrice: number;
  entries: number;
  lastExitSlot: number | null;
}

interface HeldInfo {
  openedSlot: number;
  investedSol: number;
  peakValueSol: number;
  lastValueSol: number;
  everFilled: boolean;
  exiting: boolean;
}

interface WindowStats {
  netSol: number;
  buyCount: number;
  uniqueBuyers: number;
  topBuyerShare: number;
  momentum: number;
}

const coins = new Map<string, CoinInfo>();
const held = new Map<string, HeldInfo>();
const filledCoins = new Set<string>();
const sentBuyCoins = new Set<string>();

let probeMint: string | null = null;
let firstSeenTime: number | null = null;
let lastSeenTime: number | null = null;
let peakEquitySol = 0;

function coinFor(mint: string): CoinInfo {
  let info = coins.get(mint);
  if (info === undefined) {
    info = { tape: [], peakPrice: 0, entries: 0, lastExitSlot: null };
    coins.set(mint, info);
  }
  return info;
}

function windowStats(info: CoinInfo, nowSlot: number, windowSlots: number): WindowStats {
  const startSlot = nowSlot - windowSlots;
  let buySol = 0;
  let sellSol = 0;
  let buyCount = 0;
  const buyerTotals = new Map<string, number>();
  let firstWindowPrice = 0;
  let lastWindowPrice = 0;
  let basePrice = 0;
  let seenWindowTrade = false;
  for (const trade of info.tape) {
    if (trade.slot <= startSlot) {
      basePrice = trade.price;
      continue;
    }
    if (!seenWindowTrade) {
      firstWindowPrice = trade.price;
      seenWindowTrade = true;
    }
    lastWindowPrice = trade.price;
    if (trade.isBuy) {
      buySol += trade.sol;
      buyCount += 1;
      buyerTotals.set(trade.user, (buyerTotals.get(trade.user) ?? 0) + trade.sol);
    } else {
      sellSol += trade.sol;
    }
  }
  let topBuyerShare = 1;
  if (buySol > 0) {
    let biggest = 0;
    for (const total of buyerTotals.values()) {
      if (total > biggest) biggest = total;
    }
    topBuyerShare = biggest / buySol;
  }
  let momentum = 0;
  if (seenWindowTrade) {
    const reference = basePrice > 0 ? basePrice : firstWindowPrice;
    if (reference > 0) {
      momentum = lastWindowPrice / reference - 1;
    }
  }
  return {
    netSol: buySol - sellSol,
    buyCount,
    uniqueBuyers: buyerTotals.size,
    topBuyerShare,
    momentum,
  };
}

function closeValueSol(state: BotState, batch: Batch, mint: string, tokenAmount: bigint): number {
  let virtualQuote = 0;
  let virtualToken = 0;
  let found = false;
  for (const mark of batch.marks) {
    if (mark.mint === mint) {
      virtualQuote = Number(BigInt(mark.virtual_quote_reserves));
      virtualToken = Number(BigInt(mark.virtual_token_reserves));
      found = true;
    }
  }
  if (!found) {
    const curve = state.curves.get(mint);
    if (curve === undefined) return 0;
    virtualQuote = Number(curve.virtual_quote_reserves);
    virtualToken = Number(curve.virtual_token_reserves);
  }
  const tokens = Number(tokenAmount);
  if (tokens <= 0 || virtualToken <= 0) return 0;
  const feeSol = Number(state.txFeeLamports()) / LAMPORTS;
  return (tokens * virtualQuote) / (virtualToken + tokens) / LAMPORTS * (1 - 0.0125) - feeSol;
}

function hasPendingFor(state: BotState, mint: string): boolean {
  for (const pending of state.pending.values()) {
    if (pending.order.mint === mint) return true;
  }
  return false;
}

function hasPendingSellFor(state: BotState, mint: string): boolean {
  for (const pending of state.pending.values()) {
    if (pending.order.mint === mint && pending.order.side === 'sell') return true;
  }
  return false;
}

function pendingBuySolFor(state: BotState, mint: string): number {
  let total = 0;
  for (const pending of state.pending.values()) {
    if (pending.order.mint === mint && pending.order.side === 'buy') {
      total += Number(BigInt(pending.order.quote_lamports)) / LAMPORTS;
    }
  }
  return total;
}

function realQuoteSol(state: BotState, mint: string): number {
  const curve = state.curves.get(mint);
  if (curve === undefined) return 0;
  return Number(curve.real_quote_reserves) / LAMPORTS;
}

function curvePrice(state: BotState, mint: string): number {
  const curve = state.curves.get(mint);
  if (curve === undefined) return 0;
  const virtualToken = Number(curve.virtual_token_reserves);
  if (virtualToken <= 0) return 0;
  return Number(curve.virtual_quote_reserves) / virtualToken;
}

function entrySignalOk(state: BotState, mint: string, nowSlot: number): boolean {
  const curve = state.curves.get(mint);
  if (curve === undefined || curve.complete) return false;
  const info = coinFor(mint);
  const rqSol = realQuoteSol(state, mint);
  if (rqSol < 10 || rqSol > 60) return false;
  if (curve.created_slot !== null) {
    const age = nowSlot - curve.created_slot;
    if (age < 80 || age > 20000) return false;
  } else if (info.tape.length < 10) {
    return false;
  }
  const priceNow = curvePrice(state, mint);
  if (priceNow <= 0) return false;
  if (priceNow > info.peakPrice) info.peakPrice = priceNow;
  if (info.peakPrice > 0 && priceNow < info.peakPrice * 0.75) return false;
  const wide = windowStats(info, nowSlot, 60);
  if (wide.netSol < 12) return false;
  if (wide.buyCount < 20) return false;
  if (wide.uniqueBuyers < 60) return false;
  if (wide.topBuyerShare > 0.15) return false;
  const near = windowStats(info, nowSlot, 30);
  if (near.netSol < 0) return false;
  if (near.momentum < 0.05 || near.momentum > 2.0) return false;
  return true;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const nowSlot = batch.slot;
    const orders: OrderInput[] = [];
    const feeSol = Number(state.txFeeLamports()) / LAMPORTS;

    for (const event of batch.events) {
      if (event.block_time !== null) {
        if (firstSeenTime === null || event.block_time < firstSeenTime) firstSeenTime = event.block_time;
        if (lastSeenTime === null || event.block_time > lastSeenTime) lastSeenTime = event.block_time;
      }
    }

    for (const fill of batch.fills) {
      if (fill.status !== 'filled') continue;
      if (fill.client_id.startsWith('_')) continue;
      filledCoins.add(fill.mint);
      if (fill.side === 'buy') {
        const position = held.get(fill.mint);
        if (position !== undefined) {
          position.investedSol += Number(BigInt(fill.quote_lamports)) / LAMPORTS;
          position.everFilled = true;
        }
      }
    }

    const tradedNow: string[] = [];
    const tradedSet = new Set<string>();
    for (const event of batch.events) {
      if (event.event !== 'TradeEvent') continue;
      const info = coinFor(event.mint);
      const virtualToken = Number(BigInt(event.virtual_token_reserves));
      const price = virtualToken > 0 ? Number(BigInt(event.virtual_quote_reserves)) / virtualToken : 0;
      info.tape.push({
        slot: event.slot,
        isBuy: event.is_buy,
        sol: Number(BigInt(event.sol_amount)) / LAMPORTS,
        user: event.user,
        price,
      });
      if (price > info.peakPrice) info.peakPrice = price;
      if (!tradedSet.has(event.mint)) {
        tradedSet.add(event.mint);
        tradedNow.push(event.mint);
      }
    }
    for (const info of coins.values()) {
      while (info.tape.length > 0 && info.tape[0].slot <= nowSlot - 5000) {
        info.tape.shift();
      }
    }

    let equitySol = Number(state.cash) / LAMPORTS;
    for (const [mint, holding] of state.positions) {
      const value = closeValueSol(state, batch, mint, holding.token_amount);
      if (value > 0) equitySol += value;
    }
    if (equitySol > peakEquitySol) peakEquitySol = equitySol;
    const circuitBroken = equitySol < EQUITY_FLOOR_SOL;

    let freeSol = Number(state.freeCashLamports()) / LAMPORTS;
    let exposureSol = 0;
    for (const [mint, position] of held) {
      const holding = state.positions.get(mint);
      const costSol = holding === undefined ? 0 : Number(holding.cost_lamports) / LAMPORTS;
      const committed = position.investedSol + pendingBuySolFor(state, mint);
      exposureSol += Math.max(committed, costSol);
    }

    const closedMints: string[] = [];
    for (const [mint, position] of held) {
      const holding = state.positions.get(mint);
      const pendingHere = hasPendingFor(state, mint);
      if (holding === undefined && !pendingHere) {
        const info = coinFor(mint);
        if (position.everFilled) {
          info.lastExitSlot = nowSlot;
        } else if (info.entries > 0) {
          info.entries -= 1;
        }
        closedMints.push(mint);
        continue;
      }
      if (holding === undefined) continue;
      const curve = state.curves.get(mint);
      if (curve !== undefined && curve.complete) continue;
      const valueSol = closeValueSol(state, batch, mint, holding.token_amount);
      position.lastValueSol = valueSol;
      if (valueSol > position.peakValueSol) position.peakValueSol = valueSol;
      const costSol = Number(holding.cost_lamports) / LAMPORTS;
      let shouldExit = false;
      if (costSol > 0 && valueSol < costSol * STOP_LOSS_RATIO) shouldExit = true;
      if (costSol > 0 && position.peakValueSol >= costSol * TRAIL_ARM_RATIO && valueSol < position.peakValueSol * TRAIL_DROP_RATIO) shouldExit = true;
      if (nowSlot - position.openedSlot > TIME_STOP_SLOTS) shouldExit = true;
      if (shouldExit) {
        position.exiting = true;
        if (!hasPendingSellFor(state, mint) && orders.length < MAX_ORDERS) {
          orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
        }
      } else if (!hasPendingSellFor(state, mint)) {
        position.exiting = false;
      }
    }
    for (const mint of closedMints) held.delete(mint);

    if (probeMint !== null) {
      const probeHolding = state.positions.get(probeMint);
      const probePending = hasPendingFor(state, probeMint);
      if (probeHolding !== undefined && !probePending) {
        const probeCurve = state.curves.get(probeMint);
        if ((probeCurve === undefined || !probeCurve.complete) && orders.length < MAX_ORDERS) {
          orders.push({ side: 'sell', mint: probeMint, token_amount: probeHolding.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
        }
      } else if (probeHolding === undefined && !probePending) {
        probeMint = null;
      }
    }

    if (!circuitBroken) {
      for (const [mint, position] of held) {
        if (orders.length >= MAX_ORDERS) break;
        const holding = state.positions.get(mint);
        if (holding === undefined || !position.everFilled) continue;
        if (position.exiting) continue;
        if (hasPendingFor(state, mint)) continue;
        const curve = state.curves.get(mint);
        if (curve !== undefined && curve.complete) continue;
        if (position.investedSol >= TARGET_STAKE - 0.01) continue;
        const costSol = Number(holding.cost_lamports) / LAMPORTS;
        if (costSol <= 0 || position.lastValueSol < costSol * PYRAMID_MIN_RATIO) continue;
        const info = coinFor(mint);
        if (windowStats(info, nowSlot, 30).netSol < 0) continue;
        if (realQuoteSol(state, mint) > 60) continue;
        const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
        const wantSol = Math.min(PYRAMID_ADD_SOL, TARGET_STAKE - position.investedSol);
        const exposureLeft = EXPOSURE_MAX_SOL - exposureSol;
        const sizeSol = Math.min(capSol, wantSol, exposureLeft, freeSol - feeSol);
        if (sizeSol < MIN_BUY_SOL) continue;
        const lamports = BigInt(Math.floor(sizeSol * LAMPORTS));
        if (lamports < 10000000n) continue;
        orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: BUY_SLIPPAGE_BPS });
        sentBuyCoins.add(mint);
        exposureSol += sizeSol;
        freeSol -= sizeSol + feeSol;
      }

      for (const mint of tradedNow) {
        if (orders.length >= MAX_ORDERS) break;
        if (held.size >= MAX_MAIN_POSITIONS) break;
        if (held.has(mint)) continue;
        if (mint === probeMint) continue;
        if (hasPendingFor(state, mint)) continue;
        const info = coinFor(mint);
        if (info.entries >= MAX_ENTRIES_PER_COIN) continue;
        if (info.lastExitSlot !== null && nowSlot - info.lastExitSlot < ENTRY_COOLDOWN_SLOTS) continue;
        if (!entrySignalOk(state, mint, nowSlot)) continue;
        const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
        const exposureLeft = EXPOSURE_MAX_SOL - exposureSol;
        const sizeSol = Math.min(capSol, FIRST_BUY_SOL, exposureLeft, freeSol - feeSol);
        if (sizeSol < MIN_BUY_SOL) continue;
        const lamports = BigInt(Math.floor(sizeSol * LAMPORTS));
        if (lamports < 10000000n) continue;
        orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: BUY_SLIPPAGE_BPS });
        sentBuyCoins.add(mint);
        info.entries += 1;
        held.set(mint, {
          openedSlot: nowSlot,
          investedSol: 0,
          peakValueSol: 0,
          lastValueSol: 0,
          everFilled: false,
          exiting: false,
        });
        exposureSol += sizeSol;
        freeSol -= sizeSol + feeSol;
      }
    }

    if (probeMint === null && firstSeenTime !== null && lastSeenTime !== null && orders.length < MAX_ORDERS) {
      const pace = Math.min(1, (lastSeenTime - firstSeenTime) / PROBE_PACE_SECONDS);
      const probeGoal = Math.ceil(PROBE_TARGET_COINS * pace);
      let committed = state.committedPositionCount();
      for (const order of orders) {
        if (order.side === 'buy' && !state.positions.has(order.mint) && !hasPendingFor(state, order.mint)) {
          committed += 1;
        }
      }
      if (filledCoins.size < probeGoal && committed < state.hello.caps.max_open_positions) {
        for (const mint of tradedNow) {
          if (sentBuyCoins.has(mint)) continue;
          if (filledCoins.has(mint)) continue;
          if (held.has(mint)) continue;
          if (hasPendingFor(state, mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          if (realQuoteSol(state, mint) < PROBE_MIN_RQ_SOL) continue;
          if (freeSol - feeSol < PROBE_BUY_SOL) break;
          const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
          if (capSol < PROBE_BUY_SOL) continue;
          orders.push({
            side: 'buy',
            mint,
            quote_lamports: BigInt(Math.floor(PROBE_BUY_SOL * LAMPORTS)),
            max_slippage_bps: PROBE_SLIPPAGE_BPS,
          });
          sentBuyCoins.add(mint);
          probeMint = mint;
          freeSol -= PROBE_BUY_SOL + feeSol;
          break;
        }
      }
    }

    return orders;
  },
});
