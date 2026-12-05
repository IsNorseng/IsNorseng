const [capacity, budget] = process.argv.slice(2).map(Number);
const firstBranchOnly = process.argv[4] === "one-sided";
const positionBits = BigInt(capacity);
const intervals = Array.from({ length: budget + 1 }, (_, length) =>
  Array.from({ length: capacity - length + 1 }, (_, start) => ((1 << length) - 1) << start));

const memo = new Map();
function win(demand, owned) {
  let demandsCode = 0;
  let allocationCode = 0n;
  for (let vertex = 0; vertex < 6; vertex++) {
    demandsCode = demandsCode * (budget + 1) + demand[vertex];
    allocationCode = (allocationCode << positionBits) | BigInt(owned[vertex]);
  }
  let forDemand = memo.get(demandsCode);
  if (forDemand) {
    const answer = forDemand.get(allocationCode);
    if (answer !== undefined) return answer;
  } else {
    forDemand = new Map();
    memo.set(demandsCode, forDemand);
  }

  for (const vertex of firstBranchOnly ? [2, 1, 0, 3] : [2, 1, 5, 4, 0, 3]) {
    const parent = vertex < 3 ? 0 : 3;
    const otherBranch = parent === 0 ? 3 : 0;
    const isLeaf = vertex !== parent;
    const sibling = isLeaf ? 2 * parent + 3 - vertex : otherBranch;
    const constSum = isLeaf ? demand[sibling] : demand[otherBranch];
    const allowedSum = isLeaf ? demand[parent] : budget;
    const length = demand[vertex] + 1;
    if (length + constSum > allowedSum) continue;

    const forbidden = owned[sibling] | owned[otherBranch];
    const oldSelf = owned[vertex];
    const oldParent = owned[parent];
    demand[vertex]++;
    let survives = false;
    if (intervals[length].some(mask => (mask & oldSelf) === mask)) {
      survives = win(demand, owned);
    } else {
      for (const mask of intervals[length]) {
        if (mask & forbidden) continue;
        owned[vertex] = oldSelf | mask;
        owned[parent] = oldParent | mask;
        if (win(demand, owned)) {
          survives = true;
          break;
        }
      }
      owned[vertex] = oldSelf;
      owned[parent] = oldParent;
    }
    demand[vertex]--;
    if (!survives) {
      forDemand.set(allocationCode, false);
      return false;
    }
  }
  forDemand.set(allocationCode, true);
  return true;
}

const started = performance.now();
const result = win(Array(6).fill(0), Array(6).fill(0));
console.log({ budget, capacity, result, states: [...memo.values()].reduce((sum, entries) => sum + entries.size, 0), seconds: (performance.now() - started) / 1000 });
