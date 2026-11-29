/* 记账 · 浏览器端存储与逻辑
 *
 * 把原来 Python 服务里的解析、统计、攒钱池搬到浏览器：
 * 数据存在 localStorage，界面还是同一套 HTML。
 * 分类关键词由 build_web.py 从 ledger.py 导出（window.__LEDGER_RULES__），
 * 避免两份规则各写一遍。
 */
(function () {
  "use strict";

  const RULES = window.__LEDGER_RULES__ || {
    expenseCategories: [], incomeCategories: [], keywords: {}, incomeKeywords: {},
  };
  const SEED = window.__LEDGER_SEED__ || null;
  const DB_KEY = "ledger_db_v1";

  /* ------------------------------------------------------------------ */
  /* 日期工具                                                            */
  /* ------------------------------------------------------------------ */

  function pad(n) { return String(n).padStart(2, "0"); }
  function fmtISO(d) {
    return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`;
  }
  function safeDate(y, m, d) {
    const dt = new Date(y, m - 1, d);
    const ok = dt.getFullYear() === y && dt.getMonth() === m - 1 && dt.getDate() === d;
    return ok ? dt : null;
  }
  function parseISO(s) {
    const parts = String(s).split("-").map(Number);
    if (parts.length !== 3) return null;
    return safeDate(parts[0], parts[1], parts[2]);
  }
  function addDays(d, n) {
    const x = new Date(d.getFullYear(), d.getMonth(), d.getDate());
    x.setDate(x.getDate() + n);
    return x;
  }
  function todayDate() {
    const now = new Date();
    return new Date(now.getFullYear(), now.getMonth(), now.getDate());
  }
  function monthBounds(y, m) {
    return [fmtISO(new Date(y, m - 1, 1)), fmtISO(new Date(y, m, 1))];
  }

  /* ------------------------------------------------------------------ */
  /* 解析：金额 / 日期 / 收支 / 分类                                     */
  /* ------------------------------------------------------------------ */

  const CN_DIGITS = { 零: 0, 〇: 0, 一: 1, 二: 2, 两: 2, 三: 3, 四: 4, 五: 5, 六: 6, 七: 7, 八: 8, 九: 9 };
  const CN_UNITS = { 十: 10, 百: 100, 千: 1000, 万: 10000 };

  function chineseToInt(text) {
    let total = 0, section = 0, number = 0, lastUnit = 0, afterZero = false;
    for (const ch of text) {
      if (ch in CN_DIGITS) {
        number = CN_DIGITS[ch];
        if (ch === "零" || ch === "〇") afterZero = true;
      } else if (ch in CN_UNITS) {
        const unit = CN_UNITS[ch];
        lastUnit = unit; afterZero = false;
        if (unit === 10000) {
          section = (section + number) * 10000;
          total += section; section = 0; number = 0;
        } else {
          if (number === 0) number = 1;
          section += number * unit; number = 0;
        }
      }
    }
    let value = total + section + number;
    if (number && !afterZero && [100, 1000, 10000].includes(lastUnit)) {
      value = total + section + number * (lastUnit / 10);
    }
    return value || null;
  }

  function cut(text, match) {
    return text.slice(0, match.index) + " " + text.slice(match.index + match[0].length);
  }

  function parseChineseAmount(text) {
    const centRe = /([零〇一二三四五六七八九十百千万两]+)\s*块\s*([零〇一二三四五六七八九])(?!\d)/;
    const cent = text.match(centRe);
    if (cent) {
      const yuan = chineseToInt(cent[1]) || 0;
      const jiao = chineseToInt(cent[2]) || 0;
      return [yuan + jiao / 10, cut(text, cent)];
    }

    const re = /([零〇一二三四五六七八九十百千万两]+)\s*(块钱|块|元|多|余|来|左右)?/g;
    const stripped = text.replace(/\s+$/, "");
    let best = null, m;
    while ((m = re.exec(text)) !== null) {
      const raw = m[1], suffix = m[2];
      const hasUnit = /[十百千万]/.test(raw);
      const atEnd = m.index + m[0].length === stripped.length;
      if (!suffix && !hasUnit) continue;
      if (!suffix && !atEnd) continue;
      const value = chineseToInt(raw);
      if (value) best = [value, cut(text, m)];
    }
    return best;
  }

  function parseAmount(text) {
    if (/(?<![\d])[-−]\s*\d/.test(text)) return [null, text];

    let m = text.match(/(\d+)\s*块\s*([0-9])(?!\d)/);
    if (m) return [parseFloat(m[1]) + parseFloat(m[2]) / 10, cut(text, m)];

    m = text.match(/(\d+(?:\.\d+)?)\s*([万千])/);
    if (m) return [parseFloat(m[1]) * (m[2] === "万" ? 10000 : 1000), cut(text, m)];

    m = text.match(/(\d+(?:\.\d{1,2})?)\s*(?:块钱|块|元|人民币|rmb|RMB|¥|￥)/);
    if (m) return [parseFloat(m[1]), cut(text, m)];

    const cn = parseChineseAmount(text);
    if (cn) return cn;

    const nums = [...text.matchAll(/\d+(?:\.\d{1,2})?/g)];
    if (nums.length) {
      const last = nums[nums.length - 1];
      return [parseFloat(last[0]), cut(text, last)];
    }
    return [null, text];
  }

  const WEEKDAY = { 一: 0, 二: 1, 三: 2, 四: 3, 五: 4, 六: 5, 日: 6, 天: 6, 1: 0, 2: 1, 3: 2, 4: 3, 5: 4, 6: 5, 7: 6 };

  function parseWhen(text, today) {
    for (const [word, delta] of [["大前天", 3], ["前天", 2], ["昨天", 1], ["今天", 0]]) {
      if (text.includes(word)) return [addDays(today, -delta), text.replace(word, " ")];
    }

    let m = text.match(/(\d{4})\s*[年\-/]\s*(\d{1,2})\s*[月\-/]\s*(\d{1,2})\s*[日号]?/);
    if (m) {
      const d = safeDate(+m[1], +m[2], +m[3]);
      if (d) return [d, cut(text, m)];
    }

    m = text.match(/(\d{1,2})\s*月\s*(\d{1,2})\s*[日号]?/);
    if (m) {
      const thisYear = safeDate(today.getFullYear(), +m[1], +m[2]);
      if (thisYear) {
        const days = (thisYear - today) / 86400000;
        const d = days > 60 ? safeDate(today.getFullYear() - 1, +m[1], +m[2]) : thisYear;
        if (d) return [d, cut(text, m)];
      }
    }

    m = text.match(/(上|这|本)?\s*(?:周|星期|礼拜)\s*([一二三四五六日天1-7])/);
    if (m) {
      const target = WEEKDAY[m[2]];
      const todayWd = (today.getDay() + 6) % 7;
      let delta = (todayWd - target + 7) % 7;
      if (delta === 0) delta = 7;
      if (m[1] === "上") delta += 7;
      return [addDays(today, -delta), cut(text, m)];
    }

    return [today, text];
  }

  function bestCategory(text, table, fallback) {
    let best = fallback, bestScore = 0;
    for (const name of Object.keys(table)) {
      let score = 0;
      for (const [word, weight] of table[name]) {
        if (text.includes(word)) score += weight;
      }
      if (score > bestScore) { best = name; bestScore = score; }
    }
    return best;
  }

  function detectKind(text, incomeTable) {
    let score = 0;
    for (const name of Object.keys(incomeTable)) {
      for (const [word, weight] of incomeTable[name]) {
        if (text.includes(word)) score += weight;
      }
    }
    return score >= 3 ? "income" : "expense";
  }

  function cleanNote(text) {
    let s = text.replace(/[，,。.；;：:、!！?？~～\s]+/g, " ").trim();
    s = s.replace(/^(?:花了|付了|买了|用了|花|付|在|给)/, "").trim();
    return s;
  }

  function tablesFor(db) {
    const expense = Object.assign({}, RULES.keywords);
    const income = Object.assign({}, RULES.incomeKeywords);
    for (const item of db.categories || []) {
      const words = String(item.keywords || "").split(/[,，、\s]+/).filter(Boolean);
      if (!words.length) continue;
      const target = item.kind === "income" ? income : expense;
      target[item.name] = words.map(w => [w, w.length + 2]);
    }
    return { expense, income };
  }

  function parseEntry(text, today, kind, tables) {
    const raw = String(text || "").trim();
    if (!raw) return null;

    let [day, rest] = parseWhen(raw, today || todayDate());
    let [amount, rest2] = parseAmount(rest);
    if (amount === null || !isFinite(amount) || amount <= 0) return null;

    const k = kind || detectKind(raw, tables.income);
    const category = k === "income"
      ? bestCategory(raw, tables.income, "其他收入")
      : bestCategory(raw, tables.expense, "其他");

    return {
      day: fmtISO(day),
      amount: Math.round(amount * 100) / 100,
      kind: k,
      category,
      note: cleanNote(rest2),
      raw,
    };
  }

  /* ------------------------------------------------------------------ */
  /* 存储                                                                */
  /* ------------------------------------------------------------------ */

  function emptyDB() {
    return {
      version: 1,
      expenses: [],
      goals: [],
      categories: [],
      recurring: [],
      settings: { budget: null },
      nextExpenseId: 1,
      nextGoalId: 1,
      nextRecurringId: 1,
    };
  }

  function normalizeExpense(item, fallbackId) {
    const kinds = ["expense", "income", "goal_spend"];
    return {
      id: item.id != null ? Number(item.id) : fallbackId,
      day: parseISO(item.day) ? item.day : fmtISO(todayDate()),
      amount: Number(item.amount) || 0,
      kind: kinds.includes(item.kind) ? item.kind : "expense",
      category: item.category || "其他",
      goalId: item.goalId != null ? Number(item.goalId)
        : (item.goal_id != null ? Number(item.goal_id) : null),
      note: item.note || "",
      raw: item.raw || "",
      source: item.source || "import",
      createdAt: item.createdAt || item.created_at || new Date().toISOString(),
    };
  }

  function applySeed(db, seed) {
    for (const item of seed.expenses || []) {
      db.expenses.push(normalizeExpense(item, db.nextExpenseId));
      db.nextExpenseId = Math.max(db.nextExpenseId, db.expenses[db.expenses.length - 1].id + 1);
    }
    for (const item of seed.goals || []) {
      const id = item.id != null ? Number(item.id) : db.nextGoalId;
      db.goals.push({
        id, name: item.name, target: Number(item.target) || 0,
        done: !!item.done, createdAt: item.createdAt || item.created_at || "",
      });
      db.nextGoalId = Math.max(db.nextGoalId, id + 1);
    }
    db.categories = (seed.categories || []).map(c => ({
      name: c.name, kind: c.kind || "expense", keywords: c.keywords || "",
    }));
    db.recurring = (seed.recurring || []).map(item => ({
      id: item.id != null ? Number(item.id) : db.nextRecurringId++,
      name: item.name || "周期账",
      amount: Number(item.amount) || 0,
      category: item.category || "其他",
      day: Number(item.day) || 1,
      lastPosted: item.lastPosted || item.last_posted || null,
    }));
    const budget = seed.settings && seed.settings.budget;
    db.settings.budget = budget ? Number(budget) : null;
  }

  function loadDB() {
    try {
      const raw = localStorage.getItem(DB_KEY);
      if (raw) {
        const parsed = JSON.parse(raw);
        if (parsed && Array.isArray(parsed.expenses)) {
          if (!Array.isArray(parsed.recurring)) parsed.recurring = [];
          if (!parsed.nextRecurringId) parsed.nextRecurringId = 1;
          return parsed;
        }
      }
    } catch (e) { /* 损坏就重建 */ }

    const db = emptyDB();
    if (SEED) applySeed(db, SEED);
    saveDB(db);
    return db;
  }

  function saveDB(db) {
    try { localStorage.setItem(DB_KEY, JSON.stringify(db)); } catch (e) { /* 配额满 */ }
  }

  function round2(n) { return Math.round(n * 100) / 100; }

  /* 周期账：到日子自动记一笔，每月只记一次 */
  function applyRecurring(db) {
    const today = todayDate();
    const key = `${today.getFullYear()}-${pad(today.getMonth() + 1)}`;
    const lastDay = new Date(today.getFullYear(), today.getMonth() + 1, 0).getDate();
    let changed = false;

    for (const item of db.recurring || []) {
      if (item.lastPosted === key) continue;
      const day = Math.min(Math.max(Number(item.day) || 1, 1), lastDay);
      if (today.getDate() < day) continue;

      db.expenses.push({
        id: db.nextExpenseId++,
        day: `${key}-${pad(day)}`,
        amount: Number(item.amount) || 0,
        kind: "expense",
        category: item.category || "其他",
        goalId: null,
        note: item.name || "周期账",
        raw: `[周期] ${item.name || ""}`,
        source: "recurring",
        createdAt: new Date().toISOString(),
      });
      item.lastPosted = key;
      changed = true;
    }
    if (changed) saveDB(db);
  }

  function addRecurring(db, body) {
    const name = String(body.name || "").trim();
    const amount = Number(body.amount);
    const day = Number(body.day);
    if (!name) throw new Error("名称不能为空");
    if (!isFinite(amount) || amount <= 0) throw new Error("金额要是大于 0 的有限数字");
    if (!Number.isInteger(day) || day < 1 || day > 31) throw new Error("日期要填 1–31");

    db.recurring.push({
      id: db.nextRecurringId++,
      name,
      amount: round2(amount),
      category: body.category || "其他",
      day,
      lastPosted: null,
    });
    saveDB(db);
  }

  function deleteRecurring(db, id) {
    const index = (db.recurring || []).findIndex(item => item.id === Number(id));
    if (index < 0) throw new Error("没有这条周期账");
    db.recurring.splice(index, 1);
    saveDB(db);
  }

  function quickTemplates(db) {
    const map = new Map();
    for (const e of db.expenses) {
      if (e.kind !== "expense" || !e.note) continue;
      const key = `${e.category}|${e.note}|${e.amount}`;
      const item = map.get(key) || { category: e.category, note: e.note, amount: e.amount, count: 0 };
      item.count += 1;
      map.set(key, item);
    }
    return [...map.values()]
      .filter(item => item.count >= 2)
      .sort((a, b) => b.count - a.count || b.amount - a.amount)
      .slice(0, 5);
  }

  function backupDays() {
    try {
      const raw = localStorage.getItem("ledger_last_backup");
      if (!raw) return null;
      const saved = new Date(raw);
      if (isNaN(saved.getTime())) return null;
      const today = todayDate();
      const diff = today - new Date(saved.getFullYear(), saved.getMonth(), saved.getDate());
      return Math.max(Math.floor(diff / 86400000), 0);
    } catch (e) {
      return null;
    }
  }

  /* ------------------------------------------------------------------ */
  /* 统计                                                                */
  /* ------------------------------------------------------------------ */

  function totals(db, start, end, kind) {
    let sum = 0, count = 0;
    for (const e of db.expenses) {
      if (e.kind === kind && e.day >= start && e.day < end) { sum += e.amount; count += 1; }
    }
    return [round2(sum), count];
  }

  function poolOf(db, before) {
    let pool = 0;
    for (const e of db.expenses) {
      if (before && e.day >= before) continue;
      if (e.kind === "income") pool += e.amount;
      else if (e.kind === "expense" || e.kind === "goal_spend") pool -= e.amount;
    }
    return round2(pool);
  }

  function goalRows(db) {
    const pool = poolOf(db);
    let used = 0;
    const rows = [];
    for (const goal of db.goals) {
      const target = Number(goal.target) || 0;
      if (goal.done) {
        rows.push({ id: goal.id, name: goal.name, target: round2(target), saved: round2(target),
          done: true, pct: 100, remaining: 0 });
        continue;
      }
      const available = Math.max(pool - used, 0);
      const saved = Math.min(available, target);
      used += saved;
      rows.push({
        id: goal.id, name: goal.name, target: round2(target), saved: round2(saved),
        done: false, pct: target ? Math.round(saved / target * 1000) / 10 : 0,
        remaining: round2(target - saved),
      });
    }
    return rows.sort((a, b) => (a.done === b.done ? a.id - b.id : (a.done ? 1 : -1)));
  }

  function categoryNames(db, kind) {
    const builtin = kind === "income" ? RULES.incomeCategories : RULES.expenseCategories;
    const custom = (db.categories || []).filter(c => (c.kind || "expense") === kind)
      .map(c => c.name).sort();
    return builtin.concat(custom);
  }

  function customCategories(db) {
    return (db.categories || []).slice().sort((a, b) =>
      (a.kind + a.name).localeCompare(b.kind + b.name, "zh"));
  }

  function resolveMonth(month, today) {
    let year = today.getFullYear(), mon = today.getMonth() + 1;
    if (month) {
      const parts = String(month).split("-").map(Number);
      if (parts.length >= 2 && parts[0] >= 1970 && parts[0] <= 2100 && parts[1] >= 1 && parts[1] <= 12) {
        year = parts[0]; mon = parts[1];
      }
    }
    const [start, end] = monthBounds(year, mon);
    return {
      year, mon, start, end,
      key: `${year}-${pad(mon)}`,
      label: `${year}年${mon}月`,
      isCurrent: year === today.getFullYear() && mon === today.getMonth() + 1,
    };
  }

  function analyze(db, range) {
    if (!range.isCurrent) return null;

    const [spent] = totals(db, range.start, range.end, "expense");
    const [income] = totals(db, range.start, range.end, "income");
    const monthRecords = db.expenses.filter(
      e => e.kind === "expense" && e.day >= range.start && e.day < range.end);
    if (!monthRecords.length && income === 0) return null;

    const summary = [];
    const advice = [];
    const pct = (part, whole) => (whole ? Math.round(part / whole * 100) : 0);
    const today = todayDate();
    const lastDay = new Date(range.year, range.mon, 0).getDate();

    // 1. 储蓄率
    if (income > 0) {
      const rate = pct(income - spent, income);
      summary.push({
        tone: rate >= 20 ? "good" : "info",
        text: `收入 ¥${income.toFixed(0)}，支出 ¥${spent.toFixed(0)}，攒下 ${rate}%`,
      });
      if (rate < 20) {
        advice.push(`这个月只攒下 ${rate}%，试试生活费到账当天先转出 20% 存起来`);
      }
    }

    // 2. 最大类别
    if (monthRecords.length) {
      const byCategory = new Map();
      for (const e of monthRecords) {
        byCategory.set(e.category, (byCategory.get(e.category) || 0) + e.amount);
      }
      const [topName, topAmount] = [...byCategory].sort((a, b) => b[1] - a[1])[0];
      const share = pct(topAmount, spent);
      summary.push({
        tone: share > 50 ? "warn" : "info",
        text: `主要花在「${topName}」，¥${topAmount.toFixed(0)}（占 ${share}%）`,
      });
      if (share > 45 && topName !== "居住") {
        advice.push(`「${topName}」占了一半以上，可以给它单独定个上限`);
      }
    }

    // 3. 周末 vs 工作日
    const weekday = [];
    const weekend = [];
    for (const e of monthRecords) {
      const day = parseISO(e.day);
      if (!day) continue;
      (day.getDay() === 0 || day.getDay() === 6 ? weekend : weekday).push(e.amount);
    }
    if (weekday.length >= 2 && weekend.length >= 2) {
      const avgWeekday = weekday.reduce((a, b) => a + b, 0) / weekday.length;
      const avgWeekend = weekend.reduce((a, b) => a + b, 0) / weekend.length;
      if (avgWeekend > avgWeekday * 1.3) {
        summary.push({
          tone: "info",
          text: `周末日均 ¥${avgWeekend.toFixed(0)}，是工作日的 ${(avgWeekend / avgWeekday).toFixed(1)} 倍`,
        });
        advice.push("周末出门前先定个数，别让两天花掉一周的量");
      }
    }

    // 4. 高频小额
    const small = monthRecords.filter(
      e => e.amount <= 30 && ["餐饮", "娱乐"].includes(e.category));
    if (small.length >= 6) {
      const avg = small.reduce((a, b) => a + b, 0) / small.length;
      summary.push({
        tone: "info",
        text: `小额消费 ${small.length} 笔，平均每笔 ¥${avg.toFixed(0)}`,
      });
      advice.push("小额高频最容易被忽略，把奶茶/外卖控制在每周固定次数试试");
    }

    // 5. 预算进度
    const paid = db.settings && db.settings.budget ? Number(db.settings.budget) : 0;
    const base = paid > 0 ? paid : income;
    if (base > 0 && spent > 0) {
      const elapsed = Math.min(today.getDate(), lastDay);
      const timePct = Math.round(elapsed / lastDay * 100);
      const used = pct(spent, base);
      if (used > timePct + 15) {
        const leftDays = Math.max(lastDay - elapsed, 1);
        advice.push(
          `时间过了 ${timePct}%，预算用了 ${used}%，后半程每天控制在 ¥${Math.max((base - spent) / leftDays, 0).toFixed(0)} 以内`);
      } else if (used < timePct - 15) {
        summary.push({ tone: "good", text: `预算用了 ${used}%，比时间进度（${timePct}%）慢` });
      }
    }

    // 6. 攒钱目标
    const activeGoals = goalRows(db).filter(g => !g.done);
    if (activeGoals.length) {
      const goal = activeGoals[0];
      if (goal.remaining <= 0) {
        advice.push(`「${goal.name}」已经攒够了，可以买了`);
      } else {
        const monthlySaved = income - spent;
        summary.push({
          tone: "info",
          text: `「${goal.name}」已攒 ${pct(goal.saved, goal.target)}%`,
        });
        if (monthlySaved > 0) {
          const months = Math.ceil(goal.remaining / monthlySaved);
          if (months > 0 && months <= 24) {
            advice.push(`按这个月的速度，「${goal.name}」大约还要 ${months} 个月`);
          }
        }
      }
    }

    // 7. 环比
    const prevYear = range.mon === 1 ? range.year - 1 : range.year;
    const prevMon = range.mon === 1 ? 12 : range.mon - 1;
    const [prevStart, prevEnd] = monthBounds(prevYear, prevMon);
    const [prevSpent] = totals(db, prevStart, prevEnd, "expense");
    if (prevSpent > 0 && spent > 0) {
      const change = Math.round((spent - prevSpent) / prevSpent * 100);
      if (Math.abs(change) >= 15) {
        summary.push({
          tone: change > 0 ? "warn" : "good",
          text: `支出比上个月${change > 0 ? "多" : "少"}了 ${Math.abs(change)}%`,
        });
      }
    }

    return {
      summary: summary.slice(0, 4),
      advice: advice.slice(0, 3),
    };
  }

  function escapeHtml(text) {
    return String(text == null ? "" : text).replace(/[&<>"']/g,
      ch => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[ch]));
  }

  function renderInsights(analysis) {
    if (typeof document === "undefined") return;
    const card = document.getElementById("insightCard");
    if (!card) return;
    const box = document.getElementById("insights");
    if (!box) return;

    if (!analysis || (!analysis.summary.length && !analysis.advice.length)) {
      card.style.display = "none";
      return;
    }

    card.style.display = "block";
    const summaryHtml = analysis.summary.map(item =>
      `<div class="insight ${item.tone}"><i></i><span>${escapeHtml(item.text)}</span></div>`).join("");
    const adviceHtml = analysis.advice.length
      ? `<div class="advice">${analysis.advice.map(item =>
          `<div class="advice-item">${escapeHtml(item)}</div>`).join("")}</div>`
      : "";
    box.innerHTML = summaryHtml + adviceHtml;
  }

  function buildPayload(db, month, limit, offset) {
    applyRecurring(db);
    const today = todayDate();
    const range = resolveMonth(month, today);
    const [spent, spentCount] = totals(db, range.start, range.end, "expense");
    const [income, incomeCount] = totals(db, range.start, range.end, "income");
    const pool = poolOf(db, range.end);

    const lastDay = new Date(range.year, range.mon, 0).getDate();
    const daysLeft = range.isCurrent ? Math.max(lastDay - today.getDate() + 1, 1) : 0;

    const prevYear = range.mon === 1 ? range.year - 1 : range.year;
    const prevMon = range.mon === 1 ? 12 : range.mon - 1;
    const [pStart, pEnd] = monthBounds(prevYear, prevMon);
    const [prevTotal] = totals(db, pStart, pEnd, "expense");

    const manualBudget = db.settings && db.settings.budget ? Number(db.settings.budget) : 0;
    const base = manualBudget > 0 ? manualBudget : income;
    const source = manualBudget > 0 ? "手动设置" : (income > 0 ? "本月收入" : "未设置");
    const available = base;

    const groups = {};
    for (const e of db.expenses) {
      if (e.kind !== "expense" || e.day < range.start || e.day >= range.end) continue;
      if (!groups[e.category]) groups[e.category] = { name: e.category, total: 0, count: 0 };
      groups[e.category].total += e.amount;
      groups[e.category].count += 1;
    }
    const categories = Object.values(groups)
      .map(g => ({ name: g.name, total: round2(g.total), count: g.count }))
      .sort((a, b) => b.total - a.total);

    const trend = [];
    for (let back = 6; back >= 0; back -= 1) {
      const day = addDays(today, -back);
      const key = fmtISO(day);
      let sum = 0;
      for (const e of db.expenses) {
        if (e.kind === "expense" && e.day === key) sum += e.amount;
      }
      trend.push({ day: key, label: `${day.getMonth() + 1}-${day.getDate()}`, spent: round2(sum) });
    }

    const monthRecords = db.expenses
      .filter(e => e.day >= range.start && e.day < range.end)
      .sort((a, b) => (a.day === b.day ? b.id - a.id : (a.day < b.day ? 1 : -1)));
    const totalRecords = monthRecords.length;
    const page = monthRecords.slice(offset, offset + limit).map(e => ({
      id: e.id, day: e.day, amount: e.amount, kind: e.kind, category: e.category, note: e.note,
    }));

    const payload = {
      month: range.key,
      month_label: range.label,
      is_current: range.isCurrent,
      spent, spent_count: spentCount,
      income, income_count: incomeCount,
      month_saved: round2(income - spent),
      pool,
      budget: round2(available),
      budget_base: round2(base),
      budget_source: source,
      budget_pct: available > 0 ? Math.round(spent / available * 1000) / 10 : 0,
      days_left: daysLeft,
      daily_left: available > 0 && daysLeft ? round2((available - spent) / daysLeft) : 0,
      prev_total: round2(prevTotal),
      categories,
      expense_categories: categoryNames(db, "expense"),
      income_categories: categoryNames(db, "income"),
      custom_categories: customCategories(db),
      goals: goalRows(db),
      trend,
      recent: page,
      recent_total: totalRecords,
      has_more: offset + page.length < totalRecords,
      empty_ledger: db.expenses.length === 0,
      ledger_total: db.expenses.length,
      templates: quickTemplates(db),
      recurring: (db.recurring || []).slice(),
      backup_days: backupDays(),
      analysis: analyze(db, range),
      model: false,
    };

    renderInsights(payload.analysis);
    renderRecurring(payload.recurring);
    return payload;
  }

  function renderRecurring(items) {
    if (typeof document === "undefined") return;
    const box = document.getElementById("recurringList");
    if (!box) return;
    if (!items || !items.length) {
      box.innerHTML = '<div class="empty">还没有周期账。比如每月 5 号的话费。</div>';
      return;
    }
    box.innerHTML = items.map(item => `
      <div class="rec-row">
        <span class="rec-name">${escapeHtml(item.name)}</span>
        <span class="rec-meta">每月 ${item.day} 号 · ¥${Number(item.amount).toFixed(2)}</span>
        <button class="ghost" data-recid="${item.id}">删除</button>
      </div>`).join("");
  }

  function bindRecurring() {
    const btn = document.getElementById("recBtn");
    if (!btn) return;

    btn.addEventListener("click", async () => {
      const name = document.getElementById("recName").value.trim();
      const amount = document.getElementById("recAmount").value;
      const day = document.getElementById("recDay").value;
      try {
        const res = await window.fetch("/api/recurring", {
          method: "POST", headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ action: "add", name, amount, day }),
        });
        const data = await res.json();
        if (!data.ok) throw new Error(data.error || "添加失败");
        location.reload();
      } catch (error) {
        alert(`添加失败：${error.message}`);
      }
    });

    document.getElementById("recurringList").addEventListener("click", async event => {
      const id = event.target.dataset.recid;
      if (!id) return;
      if (!confirm("删除这条周期账？已经记过的不会删除。")) return;
      await window.fetch("/api/recurring", {
        method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ action: "delete", id: Number(id) }),
      });
      location.reload();
    });
  }

  function searchEntries(db, keyword, limit) {
    const q = String(keyword || "").trim().toLowerCase();
    if (!q) return [];
    const results = [];
    for (const e of db.expenses) {
      const amountText = Number(e.amount).toFixed(2);
      const haystack = `${e.note} ${e.category} ${e.raw} ${amountText}`.toLowerCase();
      if (haystack.includes(q)) {
        results.push({ id: e.id, day: e.day, amount: e.amount, kind: e.kind, category: e.category, note: e.note });
      }
    }
    results.sort((a, b) => (a.day === b.day ? b.id - a.id : (a.day < b.day ? 1 : -1)));
    return results.slice(0, limit || 50);
  }

  /* ------------------------------------------------------------------ */
  /* 写操作                                                              */
  /* ------------------------------------------------------------------ */

  function addEntry(db, text) {
    const tables = tablesFor(db);
    const entry = parseEntry(text, todayDate(), null, tables);
    if (!entry) throw new Error("没看出金额，试试「早饭 8块」");
    entry.id = db.nextExpenseId++;
    entry.goalId = null;
    entry.source = "web";
    entry.createdAt = new Date().toISOString();
    db.expenses.push(entry);
    saveDB(db);
    return entry;
  }

  function updateEntry(db, body) {
    const entry = db.expenses.find(e => e.id === Number(body.id));
    if (!entry) throw new Error("没有这条记录");
    if (entry.kind === "goal_spend") throw new Error("买入记录不能编辑，删掉重记吧");

    const amount = Number(body.amount);
    if (!isFinite(amount) || amount <= 0) throw new Error("金额要是大于 0 的有限数字");

    const day = String(body.day || entry.day);
    if (!parseISO(day)) throw new Error("日期不对");

    const kind = body.kind || entry.kind;
    if (!["expense", "income"].includes(kind)) throw new Error("类型不对");

    let category = String(body.category || entry.category);
    if (kind !== entry.kind && !body.category && !categoryNames(db, kind).includes(category)) {
      category = kind === "income" ? "其他收入" : "其他";
    }
    if (!categoryNames(db, kind).includes(category)) throw new Error(`没有「${category}」这个分类`);

    entry.day = day;
    entry.amount = Math.round(amount * 100) / 100;
    entry.kind = kind;
    entry.category = category;
    entry.note = String(body.note || "").slice(0, 40);
    saveDB(db);
  }

  function deleteEntry(db, id) {
    const index = db.expenses.findIndex(e => e.id === Number(id));
    if (index < 0) throw new Error("没有这条记录");
    const [removed] = db.expenses.splice(index, 1);
    if (removed.kind === "goal_spend" && removed.goalId) {
      const goal = db.goals.find(g => g.id === removed.goalId);
      if (goal) goal.done = false;
    }
    saveDB(db);
    return removed;
  }

  function undo(db) {
    if (!db.expenses.length) throw new Error("账本是空的");
    const last = db.expenses.reduce((a, b) => (a.id > b.id ? a : b));
    return deleteEntry(db, last.id);
  }

  function setBudget(db, value) {
    if (value === null || value === undefined || value === "" || Number(value) === 0) {
      db.settings.budget = null;
      saveDB(db);
      return;
    }
    const amount = Number(value);
    if (!isFinite(amount) || amount <= 0) throw new Error("预算要是大于 0 的有限数字");
    db.settings.budget = amount;
    saveDB(db);
  }

  function createGoal(db, name, target) {
    const clean = String(name || "").trim();
    const amount = Number(target);
    if (!clean) throw new Error("目标名不能为空");
    if (!isFinite(amount) || amount <= 0) throw new Error("目标金额要是大于 0 的有限数字");

    const existing = db.goals.find(g => g.name === clean);
    if (existing) {
      existing.target = amount;
      existing.done = false;
    } else {
      db.goals.push({ id: db.nextGoalId++, name: clean, target: amount, done: false,
        createdAt: new Date().toISOString() });
    }
    saveDB(db);
  }

  function deleteGoal(db, name) {
    const index = db.goals.findIndex(g => g.name === name);
    if (index < 0) throw new Error("没有这个目标");
    const [removed] = db.goals.splice(index, 1);
    for (const e of db.expenses) {
      if (e.goalId === removed.id) e.goalId = null;
    }
    saveDB(db);
  }

  function buyGoal(db, name, amount) {
    const row = goalRows(db).find(g => g.name === name && !g.done);
    if (!row) throw new Error("没有进行中的目标");
    const value = Number(amount);
    if (!isFinite(value) || value <= 0) throw new Error("金额不对");
    if (row.remaining > 0) {
      throw new Error(`「${name}」还差 ¥${row.remaining.toFixed(2)} 才攒够。如果确实买了，直接记一笔支出更准确。`);
    }
    const pool = poolOf(db);
    if (value > pool + 1e-9) throw new Error(`攒钱池只有 ¥${pool.toFixed(2)}，还差 ¥${(value - pool).toFixed(2)}`);

    db.expenses.push({
      id: db.nextExpenseId++, day: fmtISO(todayDate()), amount: round2(value),
      kind: "goal_spend", category: "目标", goalId: row.id, note: name, raw: `buy ${name}`,
      source: "web", createdAt: new Date().toISOString(),
    });
    const goal = db.goals.find(g => g.id === row.id);
    if (goal) goal.done = true;
    saveDB(db);
    return `买下「${name}」¥${value.toFixed(2)}，攒钱池剩 ¥${poolOf(db).toFixed(2)}`;
  }

  function handleCategory(db, body) {
    const action = body.action;
    const name = String(body.name || "").trim();
    if (action === "add") {
      const keywords = String(body.keywords || "").trim();
      if (!name || !keywords) throw new Error("分类名和关键词都要填");
      if (RULES.expenseCategories.includes(name) || RULES.incomeCategories.includes(name)) {
        throw new Error("和内置分类重名了");
      }
      const existing = db.categories.find(c => c.name === name);
      if (existing) {
        existing.keywords = keywords;
        existing.kind = body.kind === "income" ? "income" : "expense";
      } else {
        db.categories.push({ name, kind: body.kind === "income" ? "income" : "expense", keywords });
      }
    } else if (action === "delete") {
      const index = db.categories.findIndex(c => c.name === name);
      if (index < 0) throw new Error("没有这个自定义分类");
      db.categories.splice(index, 1);
    } else {
      throw new Error("未知操作");
    }
    saveDB(db);
  }

  /* ------------------------------------------------------------------ */
  /* 导入导出                                                            */
  /* ------------------------------------------------------------------ */

  function kindLabel(kind) {
    return { expense: "支出", income: "收入", goal_spend: "买入" }[kind] || kind;
  }

  function exportCSV(db) {
    const rows = [["id", "日期", "类型", "金额", "分类", "备注", "原始输入", "创建时间"]];
    const sorted = db.expenses.slice().sort((a, b) => (a.day === b.day ? a.id - b.id : (a.day < b.day ? -1 : 1)));
    for (const e of sorted) {
      rows.push([e.id, e.day, kindLabel(e.kind), Number(e.amount).toFixed(2), e.category,
        e.note, e.raw, e.createdAt]);
    }
    return "\ufeff" + rows.map(row => row.map(cell => {
      const text = String(cell == null ? "" : cell);
      return /[",\n\r]/.test(text) ? `"${text.replace(/"/g, '""')}"` : text;
    }).join(",")).join("\r\n");
  }

  function exportJSON(db) {
    return {
      version: 1,
      exported_at: new Date().toISOString(),
      expenses: db.expenses.map(e => ({
        id: e.id, day: e.day, amount: e.amount, kind: e.kind, category: e.category,
        goal_id: e.goalId, note: e.note, raw: e.raw, source: e.source, created_at: e.createdAt,
      })),
      goals: db.goals.map(g => ({
        id: g.id, name: g.name, target: g.target, done: g.done ? 1 : 0, created_at: g.createdAt,
      })),
      categories: db.categories.map(c => ({ name: c.name, kind: c.kind, keywords: c.keywords })),
      recurring: (db.recurring || []).map(r => ({
        id: r.id, name: r.name, amount: r.amount, category: r.category,
        day: r.day, last_posted: r.lastPosted || null,
      })),
      settings: { budget: db.settings.budget ? String(db.settings.budget) : null },
    };
  }

  function importJSON(db, data) {
    if (!data || !Array.isArray(data.expenses)) throw new Error("这个文件不像账本备份");

    // 过滤掉明显损坏的行，避免一条脏数据把整页搞崩
    const clean = {
      expenses: data.expenses.filter(e => e && parseISO(e.day)
        && isFinite(Number(e.amount)) && Number(e.amount) > 0),
      goals: (data.goals || []).filter(g => g && String(g.name || "").trim()
        && isFinite(Number(g.target)) && Number(g.target) > 0),
      categories: (data.categories || []).filter(c => c && c.name),
      recurring: (data.recurring || []).filter(r => r && r.name
        && isFinite(Number(r.amount)) && Number(r.amount) > 0),
      settings: data.settings || {},
    };

    const fresh = emptyDB();
    applySeed(fresh, clean);
    db.expenses = fresh.expenses;
    db.goals = fresh.goals;
    db.categories = fresh.categories;
    db.settings = fresh.settings;
    db.nextExpenseId = fresh.nextExpenseId;
    db.nextGoalId = fresh.nextGoalId;
    saveDB(db);
  }

  /* ------------------------------------------------------------------ */
  /* fetch 拦截：把 /api/* 映射到本地逻辑                                 */
  /* ------------------------------------------------------------------ */

  function respond(obj) {
    return { ok: true, json: async () => obj };
  }

  const realFetch = typeof window.fetch === "function" ? window.fetch.bind(window) : null;

  window.fetch = async function (input, init) {
    const url = typeof input === "string" ? input : (input && input.url) || "";
    if (!url.startsWith("/api/")) {
      if (realFetch) return realFetch(input, init);
      throw new Error("no network");
    }

    const [path, query] = url.split("?");
    const params = new URLSearchParams(query || "");
    let body = {};
    try {
      if (init && init.body) body = JSON.parse(init.body);
    } catch (e) { body = {}; }

    const db = loadDB();
    const fail = message => respond({ ok: false, error: message });

    try {
      if (path === "/api/data") {
        const limit = Number(params.get("limit") || 40);
        const offset = Number(params.get("offset") || 0);
        return respond(buildPayload(db, params.get("month") || "",
          limit >= 1 && limit <= 200 ? limit : 40, Math.max(offset || 0, 0)));
      }
      if (path === "/api/search") {
        const q = (params.get("q") || "").trim();
        const results = q ? searchEntries(db, q, 200) : [];
        return respond({ ok: true, q, results, truncated: results.length >= 200 });
      }
      if (path === "/api/add") {
        const text = String(body.text || "").trim();
        if (!text) return fail("写点什么吧");
        const entry = addEntry(db, text);
        return respond({ ok: true, id: entry.id, entry, data: buildPayload(db) });
      }
      if (path === "/api/update") {
        updateEntry(db, body);
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/delete") {
        deleteEntry(db, body.id);
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/undo") {
        const removed = undo(db);
        return respond({ ok: true, message: `已撤销 #${removed.id}`, data: buildPayload(db) });
      }
      if (path === "/api/budget") {
        setBudget(db, body.amount);
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/restore") {
        const rec = body.record || {};
        const amount = Number(rec.amount);
        if (!isFinite(amount) || amount <= 0) return fail("恢复失败");
        db.expenses.push({
          id: db.nextExpenseId++,
          day: parseISO(rec.day) ? rec.day : fmtISO(todayDate()),
          amount: round2(amount),
          kind: ["expense", "income", "goal_spend"].includes(rec.kind) ? rec.kind : "expense",
          category: rec.category || "其他",
          goalId: rec.goalId != null ? Number(rec.goalId) : null,
          note: rec.note || "",
          raw: rec.raw || "",
          source: "restore",
          createdAt: new Date().toISOString(),
        });
        saveDB(db);
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/recurring") {
        if (body.action === "add") addRecurring(db, body);
        else if (body.action === "delete") deleteRecurring(db, body.id);
        else return fail("未知操作");
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/goal") {
        createGoal(db, body.name, body.target);
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/goal_delete") {
        deleteGoal(db, body.name);
        return respond({ ok: true, data: buildPayload(db) });
      }
      if (path === "/api/buy") {
        const message = buyGoal(db, body.name, body.amount);
        return respond({ ok: true, message, data: buildPayload(db) });
      }
      if (path === "/api/category") {
        handleCategory(db, body);
        return respond({ ok: true, data: buildPayload(db) });
      }
      return respond({ ok: false, error: "未知接口" });
    } catch (error) {
      return respond({ ok: false, error: error.message || String(error) });
    }
  };

  /* ------------------------------------------------------------------ */
  /* 页面上的数据按钮 / 安装提示                                          */
  /* ------------------------------------------------------------------ */

  function download(filename, text, type) {
    const blob = new Blob([text], { type: type || "text/plain;charset=utf-8" });
    const link = document.createElement("a");
    link.href = URL.createObjectURL(blob);
    link.download = filename;
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  }

  function stamp() {
    const d = new Date();
    return `${d.getFullYear()}${pad(d.getMonth() + 1)}${pad(d.getDate())}`;
  }

  function bindDataButtons() {
    const exportBtn = document.getElementById("exportBtn");
    const backupBtn = document.getElementById("backupBtn");
    const importBtn = document.getElementById("importBtn");
    if (!exportBtn) return;

    exportBtn.addEventListener("click", () => {
      download(`账单-${stamp()}.csv`, exportCSV(loadDB()), "text/csv;charset=utf-8");
    });

    backupBtn.addEventListener("click", () => {
      const text = JSON.stringify(exportJSON(loadDB()), null, 2);
      download(`记账备份-${stamp()}.json`, text, "application/json");
      try { localStorage.setItem("ledger_last_backup", fmtISO(todayDate())); } catch (e) { /* 忽略 */ }
    });

    importBtn.addEventListener("click", () => {
      const picker = document.createElement("input");
      picker.type = "file";
      picker.accept = ".json,application/json";
      picker.addEventListener("change", () => {
        const file = picker.files && picker.files[0];
        if (!file) return;
        const reader = new FileReader();
        reader.onload = () => {
          try {
            const db = loadDB();
            const text = String(reader.result || "").replace(/^\uFEFF/, "");
            importJSON(db, JSON.parse(text));
            location.reload();
          } catch (error) {
            alert(`导入失败：${error.message}`);
          }
        };
        reader.readAsText(file, "utf-8");
      });
      picker.click();
    });
  }

  function registerSW() {
    if (!("serviceWorker" in navigator)) return;
    if (!location.protocol.startsWith("http")) return;
    // 本地预览不走缓存，避免改了文件刷新还是旧页面
    if (["127.0.0.1", "localhost"].includes(location.hostname)) return;
    navigator.serviceWorker.register("sw.js").catch(() => { /* 忽略 */ });
  }

  if (typeof document !== "undefined") {
    if (document.readyState === "loading") {
      document.addEventListener("DOMContentLoaded", () => {
        bindDataButtons(); bindRecurring(); registerSW();
      });
    } else {
      bindDataButtons();
      bindRecurring();
      registerSW();
    }
  }

  // 供 Node 测试使用
  window.__LEDGER_TEST__ = {
    chineseToInt, parseAmount, parseWhen, parseEntry, cleanNote,
    tablesFor, detectKind, bestCategory,
    loadDB, saveDB, emptyDB, applySeed, poolOf, goalRows, buildPayload,
    searchEntries, addEntry, updateEntry, deleteEntry, undo, setBudget,
    createGoal, deleteGoal, buyGoal, handleCategory, exportCSV, exportJSON, importJSON,
    resolveMonth, monthBounds, RULES, DB_KEY: DB_KEY,
  };
})();
