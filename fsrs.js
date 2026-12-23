/* FSRS-5 scheduler (the algorithm Anki uses since 23.10), with Anki-style learning steps.
 * Pure functions, no DOM. Works in the browser (globalThis.FSRS) and in Node (module.exports).
 *
 * Card state: { s: stability (days), d: difficulty 1..10, state: 'new'|'learning'|'review'|'relearning',
 *               due: ms epoch, last: ms epoch of last review, reps, lapses, step }
 * Grades: 1 Again, 2 Hard, 3 Good, 4 Easy.
 */
(function (root) {
  'use strict';
  const W = [0.40255, 1.18385, 3.173, 15.69105, 7.1949, 0.5345, 1.4604, 0.0046, 1.54575, 0.1192,
             1.01925, 1.9395, 0.11, 0.29605, 2.2698, 0.2315, 2.9898, 0.51655, 0.6621];
  const DECAY = -0.5;
  const FACTOR = Math.pow(0.9, 1 / DECAY) - 1; // 19/81
  const MIN = 60 * 1000, DAY = 86400 * 1000;

  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));

  function retrievability(elapsedDays, s) {
    if (s <= 0) return 0;
    return Math.pow(1 + FACTOR * Math.max(0, elapsedDays) / s, DECAY);
  }
  function intervalFor(s, retention) {
    return (s / FACTOR) * (Math.pow(retention, 1 / DECAY) - 1);
  }
  const initS = g => Math.max(W[g - 1], 0.1);
  const initD = g => clamp(W[4] - Math.exp(W[5] * (g - 1)) + 1, 1, 10);
  function nextD(d, g) {
    const delta = -W[6] * (g - 3);
    const dp = d + delta * (10 - d) / 9;            // linear damping (FSRS-5)
    return clamp(W[7] * initD(4) + (1 - W[7]) * dp, 1, 10); // mean reversion
  }
  function recallS(d, s, r, g) {
    const hard = g === 2 ? W[15] : 1, easy = g === 4 ? W[16] : 1;
    return s * (1 + Math.exp(W[8]) * (11 - d) * Math.pow(s, -W[9]) * (Math.exp(W[10] * (1 - r)) - 1) * hard * easy);
  }
  function forgetS(d, s, r) {
    const sf = W[11] * Math.pow(d, -W[12]) * (Math.pow(s + 1, W[13]) - 1) * Math.exp(W[14] * (1 - r));
    return Math.min(sf, s);
  }
  const shortTermS = (s, g) => s * Math.exp(W[17] * (g - 3 + W[18]));

  /* Day boundary at 4 am local time, like Anki. Returns an integer day number. */
  function dayNumber(ms, rolloverHour) {
    const d = new Date(ms - (rolloverHour ?? 4) * 3600 * 1000);
    return Math.floor(Date.UTC(d.getFullYear(), d.getMonth(), d.getDate()) / DAY);
  }
  /* ms timestamp of the start (rollover) of day number n, local time. */
  function dayStart(n, rolloverHour) {
    const u = new Date(n * DAY);
    return new Date(u.getUTCFullYear(), u.getUTCMonth(), u.getUTCDate(), rolloverHour ?? 4).getTime();
  }

  /* Deterministic fuzz in [-f, +f] from the card id, so phone and laptop agree. */
  function fuzz(id, reps) {
    let h = 2166136261;
    const str = id + ':' + reps;
    for (let i = 0; i < str.length; i++) { h ^= str.charCodeAt(i); h = Math.imul(h, 16777619); }
    return ((h >>> 0) / 4294967295) * 2 - 1;
  }
  function daysToInterval(rawDays, opt, id, reps) {
    let iv = Math.max(1, Math.round(rawDays));
    if (iv >= 3) {
      const f = Math.max(1, Math.round(iv * 0.05));
      iv = iv + Math.round(fuzz(id, reps) * f);
    }
    return clamp(iv, 1, opt.maxInterval);
  }

  function newCard() {
    return { s: 0, d: 0, state: 'new', due: 0, last: 0, reps: 0, lapses: 0, step: 0 };
  }

  /* Schedule one review. Returns a NEW state object (input is not mutated).
   * opt: { retention, maxInterval, learnSteps (minutes), relearnSteps (minutes), rollover, id } */
  function review(card, g, now, opt) {
    const c = Object.assign({}, card);
    const steps = opt.learnSteps, rsteps = opt.relearnSteps;
    const today = dayNumber(now, opt.rollover);
    const toReview = (s) => {
      const iv = daysToInterval(intervalFor(s, opt.retention), opt, opt.id || '', c.reps);
      c.state = 'review'; c.step = 0;
      c.due = dayStart(today + iv, opt.rollover);
      c.ivl = iv;
    };

    if (c.state === 'new') {
      c.s = initS(g); c.d = initD(g);
      c.reps = 1; c.last = now;
      if (g === 1) { c.state = 'learning'; c.step = 0; c.due = now + steps[0] * MIN; }
      else if (g === 2) { c.state = 'learning'; c.step = 0; c.due = now + (steps.length > 1 ? (steps[0] + steps[1]) / 2 : steps[0] * 1.5) * MIN; }
      else if (g === 3) {
        if (steps.length > 1) { c.state = 'learning'; c.step = 1; c.due = now + steps[1] * MIN; }
        else toReview(c.s);
      } else toReview(c.s);
      return c;
    }

    const elapsedDays = c.last ? (dayNumber(now, opt.rollover) - dayNumber(c.last, opt.rollover)) : 0;
    const r = retrievability(elapsedDays, c.s);
    c.reps += 1;

    if (c.state === 'learning' || c.state === 'relearning') {
      const st = c.state === 'learning' ? steps : rsteps;
      c.s = shortTermS(c.s, g);
      c.d = nextD(c.d, g);
      c.last = now;
      if (g === 1) { c.step = 0; c.due = now + st[0] * MIN; }
      else if (g === 2) { c.due = now + (st[c.step] ?? st[st.length - 1]) * MIN; }
      else if (g === 3) {
        if (c.step + 1 < st.length) { c.step += 1; c.due = now + st[c.step] * MIN; }
        else toReview(c.s);
      } else toReview(c.s);
      return c;
    }

    // review state
    if (elapsedDays < 1) {
      // reviewed again on the same day (e.g. cram / cold test): short-term update only
      c.s = shortTermS(c.s, g);
    } else if (g === 1) {
      c.s = forgetS(c.d, c.s, r);
    } else {
      c.s = recallS(c.d, c.s, r, g);
    }
    c.d = nextD(c.d, g);
    c.last = now;
    if (g === 1) {
      c.lapses += 1;
      if (rsteps.length) { c.state = 'relearning'; c.step = 0; c.due = now + rsteps[0] * MIN; }
      else toReview(c.s);
    } else {
      toReview(c.s);
    }
    return c;
  }

  /* Human-readable preview of the next interval for each grade. */
  function preview(card, now, opt) {
    const out = {};
    for (const g of [1, 2, 3, 4]) {
      const n = review(card, g, now, opt);
      const ms = n.due - now;
      out[g] = ms < 60 * MIN ? Math.max(1, Math.round(ms / MIN)) + 'm' : n.ivl ? fmtDays(n.ivl) : ms < DAY * 0.9 ? Math.round(ms / 3600e3) + 'h' : fmtDays(Math.round(ms / DAY));
    }
    return out;
  }
  function fmtDays(d) {
    if (d < 30) return d + 'd';
    if (d < 365) return (d / 30).toFixed(d < 300 ? 1 : 0).replace(/\.0$/, '') + 'mo';
    return (d / 365).toFixed(1).replace(/\.0$/, '') + 'y';
  }

  const api = { W, review, preview, retrievability, intervalFor, newCard, dayNumber, dayStart, fmtDays, DAY, MIN };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  root.FSRS = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
