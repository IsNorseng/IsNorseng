import HierarchyFinite
import Std.Data.HashMap.Lemmas

namespace ResourceHierarchy.FiniteGame

private abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Cache := Std.HashMap Key Bool

private def key (fuel : ℕ) (p : Position) : Key :=
  (fuel, p.left, p.right, p.other, p.leftMask, p.rightMask, p.parentMask, p.otherMask)

private theorem key_injective {f g : ℕ} {p q : Position} (h : key f p = key g q) :
    f = g ∧ p = q := by
  cases p
  cases q
  simpa [key, Position.mk.injEq, and_assoc] using h

private def CacheValid (C K : ℕ) (cache : Cache) : Prop :=
  ∀ f p b, cache[key f p]? = some b → b = wins C K f p

private theorem CacheValid.insert {C K f : ℕ} {p : Position} {b : Bool} {m : Cache}
    (hm : CacheValid C K m) (hb : b = wins C K f p) :
    CacheValid C K (m.insert (key f p) b) := by
  intro g q v h
  rw [Std.HashMap.getElem?_insert] at h
  by_cases he : key f p = key g q
  · have ⟨rfl, rfl⟩ := key_injective he
    simp only [beq_self_eq_true, if_true, Option.some.injEq] at h
    exact h ▸ hb
  · have hn : (key f p == key g q) = false := beq_false_of_ne he
    simp [hn] at h
    exact hm g q v h

private def memoAny (call : Position → Cache → Bool × Cache) : List Position → Cache → Bool × Cache
  | [], table => (false, table)
  | p :: ps, table =>
    let result := call p table
    if result.1 then result else memoAny call ps result.2

private theorem memoAny_correct {C K f : ℕ} {call : Position → Cache → Bool × Cache}
    (hcall : ∀ p m, CacheValid C K m → (call p m).1 = wins C K f p ∧ CacheValid C K (call p m).2)
    (ps : List Position) (table : Cache) (hm : CacheValid C K table) :
    (memoAny call ps table).1 = ps.any (wins C K f) ∧ CacheValid C K (memoAny call ps table).2 := by
  induction ps generalizing table with
  | nil => exact ⟨rfl, hm⟩
  | cons p ps ih =>
    obtain ⟨hv, hh⟩ := hcall p table hm
    cases he : (call p table).1 with
    | false =>
      have hr : wins C K f p = false := hv.symm.trans he
      simpa [memoAny, he, hr] using ih (call p table).2 hh
    | true =>
      have hr : wins C K f p = true := hv.symm.trans he
      simp [memoAny, he, hr, hh]

private def memoChildren (C : ℕ) (call : Position → Cache → Bool × Cache) (p : Position)
    (table : Cache) : Bool × Cache :=
  let q := memoAny call (nextOther C p) table
  if !q.1 then q else
    let l := memoAny call (nextLeft C p) q.2
    if !l.1 then l else memoAny call (nextRight C p) l.2

private theorem memoChildren_correct {C K f : ℕ} {call : Position → Cache → Bool × Cache}
    (hcall : ∀ p m, CacheValid C K m → (call p m).1 = wins C K f p ∧ CacheValid C K (call p m).2)
    (p : Position) (table : Cache) (hm : CacheValid C K table) :
    (memoChildren C call p table).1 =
      ((nextOther C p).any (wins C K f) && (nextLeft C p).any (wins C K f) &&
        (nextRight C p).any (wins C K f)) ∧ CacheValid C K (memoChildren C call p table).2 := by
  obtain ⟨qv, qh⟩ := memoAny_correct hcall (nextOther C p) table hm
  cases he : (memoAny call (nextOther C p) table).1 with
  | false =>
    have hr : (nextOther C p).any (wins C K f) = false := qv.symm.trans he
    simp [memoChildren, he, hr, qh]
  | true =>
    have hr : (nextOther C p).any (wins C K f) = true := qv.symm.trans he
    obtain ⟨lv, lh⟩ := memoAny_correct hcall (nextLeft C p) (memoAny call (nextOther C p) table).2 qh
    cases hle : (memoAny call (nextLeft C p) (memoAny call (nextOther C p) table).2).1 with
    | false =>
      have hlr : (nextLeft C p).any (wins C K f) = false := lv.symm.trans hle
      simp [memoChildren, he, hr, hle, hlr, lh]
    | true =>
      have hlr : (nextLeft C p).any (wins C K f) = true := lv.symm.trans hle
      simpa [memoChildren, he, hr, hle, hlr] using
        memoAny_correct hcall (nextRight C p) _ lh

private def freeBlock (capacity length forbidden : ℕ) : Bool :=
  let bits := 2 ^ length - 1
  (List.range (capacity + 1 - length)).any fun start => (bits <<< start) &&& forbidden == 0

private theorem freeBlock_correct (capacity length forbidden : ℕ) :
    freeBlock capacity length forbidden = !(options capacity length 0 forbidden).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [freeBlock, options]
  split
  · rename_i he
    have hex := List.any_eq_true.mp he
    obtain ⟨b, hb, hz⟩ := hex
    have heq : b = 0 := by
      have heq' : b &&& 0 = b := beq_iff_eq.mp hz
      calc
        b = b &&& 0 := heq'.symm
        _ = 0 := by simp
    obtain ⟨x, hx, hxb⟩ := List.mem_map.mp hb
    exact ⟨fun _ => rfl, fun _ => List.any_eq_true.mpr ⟨x, hx, by
      change block x length &&& forbidden == 0
      simp [hxb, heq]⟩⟩
  · simp [List.any_eq_true, block]

private def traceFast (C K : ℕ) (p : Position) : Bool :=
  freeBlock C (K - p.right - p.other) (p.rightMask ||| p.otherMask) &&
  freeBlock C (K - p.left - p.other) (p.leftMask ||| p.otherMask) &&
  freeBlock C (K - p.other) p.otherMask &&
  freeBlock C (K - p.left - p.right) p.parentMask

private theorem traceFast_correct (C K : ℕ) (p : Position) :
    traceFast C K p = traceOne C K p := by
  simp only [traceFast, traceOne, freeBlock_correct]

private def memoWins (C K : ℕ) : ℕ → Position → Cache → Bool × Cache
  | 0, _, table => (true, table)
  | f + 1, p, table =>
    if p.total ≥ K then (true, table)
    else if !traceFast C K p then (false, table)
    else match table[key (f + 1) p]? with
      | some b => (b, table)
      | none =>
        let result := memoChildren C (memoWins C K f) p table
        (result.1, result.2.insert (key (f + 1) p) result.1)

private theorem memoWins_correct (C K f : ℕ) (p : Position) (m : Cache) (hm : CacheValid C K m) :
    (memoWins C K f p m).1 = wins C K f p ∧ CacheValid C K (memoWins C K f p m).2 := by
  induction f generalizing p m with
  | zero => exact ⟨rfl, hm⟩
  | succ f ih =>
    by_cases htotal : p.total ≥ K
    · simp [memoWins, wins, htotal, hm]
    cases htrace : traceOne C K p with
    | false => simp [memoWins, wins, htotal, traceFast_correct, htrace, hm]
    | true =>
      cases hfound : m[key (f + 1) p]? with
      | some b =>
        have hb := hm (f + 1) p b hfound
        simpa [memoWins, htotal, traceFast_correct, htrace, hfound] using And.intro hb hm
      | none =>
        obtain ⟨hv, hh⟩ := memoChildren_correct (fun q t ht => ih q t ht) p m hm
        have he : (memoChildren C (memoWins C K f) p m).1 = wins C K (f + 1) p := by
          simpa [wins, htotal, htrace] using hv
        simpa [memoWins, htotal, traceFast_correct, htrace, hfound] using And.intro he (hh.insert he)

/-- Memoized minimax on the same successors and stopping conditions as `wins`. -/
def runMemo (C K fuel : ℕ) (p : Position) : Bool :=
  (memoWins C K fuel p ∅).1

theorem runMemo_correct (C K fuel : ℕ) (p : Position) :
    runMemo C K fuel p = wins C K fuel p := by
  exact (memoWins_correct C K fuel p ∅ (by intro f q b h; simp at h)).1

end ResourceHierarchy.FiniteGame
