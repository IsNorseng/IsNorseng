// Exact, one-sided depth-two grid game. Scratch computation, no Lean check.
const [capacity, budget, stateLimit = 2_000_000] = process.argv.slice(2).map(Number);
if (!Number.isSafeInteger(capacity) || !Number.isSafeInteger(budget) ||
    !Number.isSafeInteger(stateLimit) || budget < 1 || budget > capacity ||
    capacity > 22 || stateLimit < 1) {
  throw new Error('Use positive integer budget <= capacity <= 22 and positive state limit.');
}

const started = performance.now();
const maskCount = 1 << capacity;
const allCells = maskCount - 1;
const code = new Float64Array(maskCount);
const reflection = new Uint32Array(maskCount);
const maximumGap = new Uint8Array(maskCount);
const powers = Array.from({ length: capacity }, (_, i) => 5 ** i);
const intervals = Array.from({ length: budget + 1 }, (_, size) =>
  Array.from({ length: capacity - size + 1 }, (_, start) => ((1 << size) - 1) << start));

for (let mask = 0; mask < maskCount; mask++) {
  if (mask) {
    const lowBit = 31 - Math.clz32(mask & -mask);
    const remaining = mask & (mask - 1);
    code[mask] = code[remaining] + powers[lowBit];
    reflection[mask] = reflection[remaining] | (1 << (capacity - lowBit - 1));
  }
  let run = 0;
  for (let i = 0; i < capacity; i++) {
    if (mask & (1 << i)) run = 0;
    else maximumGap[mask] = Math.max(maximumGap[mask], ++run);
  }
}

const memo = Array.from({ length: (budget + 1) ** 3 }, () => null);
let states = 0;
const limitReached = Symbol('state limit');

// Each cell is free (0), assigned to A (1), B (2), their parent alone (3),
// or the other root branch Q (4). A and B masks are subsets of P.
const maskCode = (A, B, P, Q) => 3 * code[P] - 2 * code[A] - code[B] + 4 * code[Q];
const contains = (mask, length) => maximumGap[allCells ^ mask] >= length;

function win(a, b, q, A, B, P, Q) {
  if (a + b + q === budget) return true;

  // Each possible jump filling the remaining budget is an admissible request.
  if (maximumGap[B | Q] < budget - b - q || maximumGap[A | Q] < budget - a - q ||
      maximumGap[Q] < budget - q || maximumGap[P] < budget - a - b) return false;

  if (a > b || (a === b && A > B)) {
    [a, b] = [b, a];
    [A, B] = [B, A];
  }
  const demandKey = (a * (budget + 1) + b) * (budget + 1) + q;
  const table = memo[demandKey] || (memo[demandKey] = new Map());
  let reflected = maskCode(reflection[A], reflection[B], reflection[P], reflection[Q]);
  if (a === b) reflected = Math.min(reflected,
    maskCode(reflection[B], reflection[A], reflection[P], reflection[Q]));
  const key = Math.min(maskCode(A, B, P, Q), reflected);
  const previous = table.get(key);
  if (previous !== undefined) return previous;
  if (++states > stateLimit) throw limitReached;

  const placeParent = (nextA, nextB, newA, newB, newParent) => {
    if (contains(newParent, nextA + nextB)) return win(nextA, nextB, q, newA, newB, newParent, Q);
    for (const interval of intervals[nextA + nextB]) {
      if (!(interval & Q) && win(nextA, nextB, q, newA, newB, newParent | interval, Q)) return true;
    }
    return false;
  };

  let survivesQ = false;
  if (contains(Q, q + 1)) survivesQ = win(a, b, q + 1, A, B, P, Q);
  else for (const interval of intervals[q + 1]) {
    if (!(interval & P) && win(a, b, q + 1, A, B, P, Q | interval)) {
      survivesQ = true;
      break;
    }
  }
  let survivesA = false;
  if (survivesQ) {
    if (contains(A, a + 1)) survivesA = placeParent(a + 1, b, A, B, P);
    else for (const interval of intervals[a + 1]) {
      if (!(interval & (B | Q)) && placeParent(a + 1, b, A | interval, B, P | interval)) {
        survivesA = true;
        break;
      }
    }
  }
  let survivesB = false;
  if (survivesA) {
    if (contains(B, b + 1)) survivesB = placeParent(a, b + 1, A, B, P);
    else for (const interval of intervals[b + 1]) {
      if (!(interval & (A | Q)) && placeParent(a, b + 1, A, B | interval, P | interval)) {
        survivesB = true;
        break;
      }
    }
  }
  table.set(key, survivesB);
  return survivesB;
}

let result;
try {
  result = win(0, 0, 0, 0, 0, 0, 0);
} catch (error) {
  if (error !== limitReached) throw error;
  result = 'state limit reached';
}
console.log({ capacity, budget, result, states, milliseconds: performance.now() - started });
