const [capacity, budget] = process.argv.slice(2).map(Number);
const positionBits = BigInt(capacity);
const intervals = Array.from({ length: budget + 1 }, (_, length) =>
  Array.from({ length: capacity - length + 1 }, (_, start) => ((1 << length) - 1) << start));

const memo = new Map();
const choices = new Map();
function key(demand, owned) {
  let result = 0n;
  for (const mask of owned) result = (result << positionBits) | BigInt(mask);
  for (const r of demand) result = result * BigInt(budget + 1) + BigInt(r);
  return result;
}

function place(demand, owned, changed, onFinished) {
  if (changed.length === 0) return onFinished();
  const [vertex, ...remaining] = changed;
  const leaf = vertex < 2;
  const oldSelf = owned[vertex];
  const oldParent = owned[2];
  const forbidden = leaf ? owned[1 - vertex] | owned[3] : owned[5 - vertex];
  const candidates = intervals[vertex === 2 ? demand[0] + demand[1] : demand[vertex]];
  if (candidates.some(mask => (mask & oldSelf) === mask)) return place(demand, owned, remaining, onFinished);
  for (const mask of candidates) {
    if (mask & forbidden) continue;
    owned[vertex] = oldSelf | mask;
    if (leaf) owned[2] = oldParent | mask;
    if (place(demand, owned, remaining, onFinished)) {
      owned[vertex] = oldSelf;
      owned[2] = oldParent;
      return true;
    }
  }
  owned[vertex] = oldSelf;
  owned[2] = oldParent;
  return false;
}

function win(demand, owned) {
  const state = key(demand, owned);
  if (memo.has(state)) return memo.get(state);
  if (demand[0] + demand[1] + demand[3] < budget) {
    for (const vertex of [0, 1, 3]) {
      const changed = vertex < 2 ? [vertex, 2] : [3];
      demand[vertex]++;
      const survives = place(demand, owned, changed, () => win(demand, owned));
      demand[vertex]--;
      if (!survives) {
        memo.set(state, false);
        choices.set(state, vertex);
        return false;
      }
    }
  }
  memo.set(state, true);
  return true;
}

const started = performance.now();
const demand = [0, 0, 0, 0];
const owned = [0, 0, 0, 0];
const result = win(demand, owned);
console.log({ budget, capacity, result, states: memo.size, seconds: (performance.now() - started) / 1000 });
if (!result) {
  const histories = new Set();
  let nodes = 0;
  function explore(path) {
    nodes++;
    const vertex = choices.get(key(demand, owned));
    if (vertex === undefined) throw new Error("winning state appeared in certificate");
    const changed = vertex < 2 ? [vertex, 2] : [3];
    const next = path + "ABPQ"[vertex];
    histories.add(next);
    demand[vertex]++;
    place(demand, owned, changed, () => {
      explore(next);
      return false;
    });
    demand[vertex]--;
  }
  explore("");
  console.log({ nodes, histories: [...histories].sort() });
}
