const [capacity, budget, maxRounds] = process.argv.slice(2).map(Number);
const maskRadix = 2 ** capacity;
const intervals = Array.from({ length: budget + 1 }, (_, length) =>
  Array.from({ length: capacity - length + 1 }, (_, start) => ((1 << length) - 1) << start));
const memo = Array.from({length: maxRounds + 1}, () => new Map());
const mapDemand = (a, b, q) => ((a * (budget + 1) + b) * (budget + 1) + q);
const mapOwned = (a, b, p, q) => capacity < 14
  ? ((a * maskRadix + b) * maskRadix + p) * maskRadix + q
  : `${a},${b},${p},${q}`;

function children(length, owned, forbidden) {
  const candidates = intervals[length];
  if (candidates.some(mask => (mask & owned) === mask)) return [owned];
  return [...new Set(candidates.filter(mask => !(mask & forbidden)).map(mask => mask | owned))];
}

function answers(request, old, a, b, q, ownA, ownB, ownP, ownQ, test) {
  const [nextA, nextB, nextQ] = request;
  for (const setA of nextA === a ? [ownA] : children(nextA, ownA, ownB | ownQ)) {
    for (const setB of nextB === b ? [ownB] : children(nextB, ownB, setA | ownQ)) {
      const parent = ownP | setA | setB;
      for (const setQ of nextQ === q ? [ownQ] : children(nextQ, ownQ, parent)) {
        for (const setP of nextA + nextB === a + b ? [ownP] : children(nextA + nextB, parent, setQ)) {
          if (test(setA, setB, setP, setQ)) return true;
        }
      }
    }
  }
  return false;
}

const options = new Map();
function requests(a,b,q) {
  const k = mapDemand(a,b,q);
  if (options.has(k)) return options.get(k);
  const result=[];
  for (let da=0; da<=budget-a-b-q; da++)
    for (let db=0; da+db<=budget-a-b-q; db++)
      for(let dq=0; da+db+dq<=budget-a-b-q; dq++)
        if (da+db+dq>0) result.push([a+da,b+db,q+dq]);
  result.sort((x,y) => y[0]+y[1]+y[2]-x[0]-x[1]-x[2]);
  options.set(k,result);
  return result;
}

function win(depth, a, b, q, ownA, ownB, ownP, ownQ) {
  if (depth === 0 || a + b + q === budget) return true;
  const k=mapDemand(a,b,q);
  if(!memo[depth].has(k)) memo[depth].set(k,new Map());
  const sub=memo[depth].get(k);
  const s=mapOwned(ownA,ownB,ownP,ownQ);
  if(sub.has(s)) return sub.get(s) === true;
  for (const request of requests(a,b,q)) {
    if (!answers(request, null, a,b,q,ownA,ownB,ownP,ownQ,
      (x,y,z,w) => win(depth-1, request[0], request[1], request[2], x,y,z,w))) {
      sub.set(s,request);
      return false;
    }
  }
  sub.set(s,true);
  return true;
}

const start=performance.now();
const ok=win(maxRounds,0,0,0,0,0,0,0);
console.log({capacity,budget,maxRounds,ok,seconds:(performance.now()-start)/1000,
  states:memo.map(m=>[...m.values()].reduce((r,x)=>r+x.size,0))});
if (!ok) {
  const plays=new Set();
  const seen=new Set();
  function inspect(d,a,b,q,x,y,z,w,history) {
    const next=memo[d].get(mapDemand(a,b,q)).get(mapOwned(x,y,z,w));
    if(!next || next===true) throw new Error('invalid losing position');
    const key=history+next.join(',')+';';
    plays.add(key);
    const id=key+[x,y,z,w].join(',');
    if(seen.has(id)) return false;
    seen.add(id);
    answers(next,null,a,b,q,x,y,z,w,(A,B,P,Q)=>inspect(d-1,...next,A,B,P,Q,key));
    return false;
  }
  inspect(maxRounds,0,0,0,0,0,0,0,'');
  console.log({states:seen.size,total:plays.size,first:[...plays].slice(0,100)});
}
