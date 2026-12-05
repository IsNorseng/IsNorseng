import HierarchyMain
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Interval.Set.Disjoint

open Set

namespace ResourceHierarchy

private abbrev Block (length : ℕ) := Fin (6 - length)

local instance finiteExistsDecidable {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) := Fintype.decidableExistsFintype

private abbrev Separated {a b : ℕ} (left : Block a) (right : Block b) : Prop :=
  left.val + a ≤ right.val ∨ right.val + b ≤ left.val

/-- The first leaf grows to two units, and its parent grows to three units.
The next round can give a unit to the other branch, or grow the second leaf
to two units. The two possible next rounds must share the same allocations
from the current round. -/
private abbrev CanGrow (first second : Block 1) (parent : Block 2) : Prop :=
  ∃ nextFirst : Block 2, ∃ nextParent : Block 3,
    Separated nextFirst second ∧
    (∃ otherBranch : Block 1,
      Separated otherBranch first ∧ Separated otherBranch second ∧
      Separated otherBranch parent ∧ Separated otherBranch nextFirst ∧
      Separated otherBranch nextParent) ∧
    (∃ nextSecond : Block 2, Separated nextSecond first ∧
      Separated nextSecond nextFirst)

/-- The adversary first asks for one unit for each of two siblings and two
for their parent. It may next ask for two units in the other branch, grow
either leaf to three, or grow either leaf to two and branch once more. -/
private theorem no_five_cell_certificate :
    ¬ ∃ first second : Block 1, ∃ parent : Block 2,
      Separated first second ∧
      (∃ otherBranch : Block 2, Separated otherBranch first ∧
        Separated otherBranch second ∧ Separated otherBranch parent) ∧
      (∃ grownFirst : Block 3, Separated grownFirst second) ∧
      (∃ grownSecond : Block 3, Separated grownSecond first) ∧
      CanGrow first second parent ∧ CanGrow second first parent := by
  decide

private structure GridWitness (length : ℕ) (space : Set ℝ) where
  left : ℝ
  block : Block length
  positive : 0 < length
  within : Ioo left (left + (length : ℝ) / 4) ⊆ space
  nonnegative : 0 ≤ 4 * left
  snapped : block.val = ⌊4 * left⌋₊

private theorem grid_witness {space : Set ℝ} {c : ℝ} {length : ℕ}
    (hc : c < 3 / 2) (hpos : 0 < length) (hpool : space ⊆ Ioo 0 c)
    (hinterval : ∃ left, Ioo left (left + (length : ℝ) / 4) ⊆ space) :
    Nonempty (GridWitness length space) := by
  obtain ⟨left, hleft⟩ := hinterval
  have hposR : (0 : ℝ) < (length : ℝ) := by exact_mod_cast hpos
  have hs : left < left + (length : ℝ) / 4 := by linarith
  obtain ⟨hlo, hhi⟩ := (Set.Ioo_subset_Ioo_iff hs).mp (hleft.trans hpool)
  have hscaled : 0 ≤ 4 * left := by linarith
  have hposSum : 0 ≤ 4 * left + (length : ℝ) := by linarith
  have hf : ⌊4 * left + (length : ℝ)⌋₊ < 6 :=
    (Nat.floor_lt hposSum).mpr (by norm_num; linarith)
  rw [Nat.floor_add_natCast hscaled] at hf
  exact ⟨⟨left, ⟨⌊4 * left⌋₊, by omega⟩, hpos, hleft, hscaled, rfl⟩⟩

private theorem GridWitness.separated {a b : ℕ} {S T : Set ℝ}
    (left : GridWitness a S) (right : GridWitness b T) (h : Disjoint S T) :
    Separated left.block right.block := by
  have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast left.positive
  have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast right.positive
  have hi := Set.Ioo_disjoint_Ioo.mp (h.mono left.within right.within)
  have hsep : left.left + (a : ℝ) / 4 ≤ right.left ∨
      right.left + (b : ℝ) / 4 ≤ left.left := by
    rw [min_le_iff] at hi
    rcases le_total left.left right.left with hl | hr
    · rw [max_eq_right hl] at hi
      rcases hi with h | h
      · exact Or.inl h
      · linarith
    · rw [max_eq_left hr] at hi
      rcases hi with h | h
      · linarith
      · exact Or.inr h
  change left.block.val + a ≤ right.block.val ∨ right.block.val + b ≤ left.block.val
  rw [left.snapped, right.snapped]
  rcases hsep with hsep | hsep
  · exact Or.inl (by
      rw [← Nat.floor_add_natCast left.nonnegative]
      exact Nat.floor_le_floor (by linarith))
  · exact Or.inr (by
      rw [← Nat.floor_add_natCast right.nonnegative]
      exact Nat.floor_le_floor (by linarith))

private structure Profile where
  other : ℕ
  parent : ℕ
  first : ℕ
  second : ℕ

private def Profile.count (q : Profile) : Path → ℕ
  | [] => 4
  | [true] => q.other
  | [false] => q.parent
  | [false, false] => q.first
  | [false, true] => q.second
  | _ => 0

private abbrev Profile.Permitted (q : Profile) : Prop :=
  q.other + q.parent ≤ 4 ∧ q.first + q.second ≤ q.parent

private theorem Profile.tree {q : Profile} (h : q.Permitted) (p : Path) :
    q.count (p ++ [false]) + q.count (p ++ [true]) ≤ q.count p := by
  rcases p with _ | ⟨b, _ | ⟨e, p⟩⟩
  · simpa [Profile.count, Nat.add_comm] using h.1
  · cases b
    · simpa [Profile.count] using h.2
    · simp [Profile.count]
  · cases p <;> cases b <;> cases e <;> simp [Profile.count]

private abbrev Profile.Extends (old new : Profile) : Prop :=
  old.other ≤ new.other ∧ old.parent ≤ new.parent ∧
    old.first ≤ new.first ∧ old.second ≤ new.second

private theorem Profile.count_mono {old new : Profile} (h : old.Extends new) (p : Path) :
    old.count p ≤ new.count p := by
  rcases h with ⟨ho,hp,hf,hs⟩
  rcases p with _ | ⟨b, _ | ⟨e, p⟩⟩
  · rfl
  · cases b <;> assumption
  · cases p <;> cases b <;> cases e <;> simp [Profile.count, hf, hs]

private abbrev preparation : Profile := ⟨0, 0, 0, 0⟩
private abbrev initial : Profile := ⟨0, 2, 1, 1⟩

private def stateAt (middle final : Profile) : ℕ → Profile
  | 0 => preparation
  | 1 => initial
  | 2 => middle
  | _ + 3 => final

private noncomputable def play (middle final : Profile) (t : ℕ) (p : Path) : ℝ :=
  ((stateAt middle final t).count p : ℝ) / 4

private theorem plays_legal (d : ℕ) {middle final : Profile}
    (middleLegal : middle.Permitted) (finalLegal : final.Permitted)
    (middleGrows : initial.Extends middle) (finalGrows : middle.Extends final) :
    Legal d (play middle final) := by
  refine ⟨fun t => by simp [play, Profile.count], ?_, ?_, ?_, ?_⟩
  · intro t p
    simp only [play]
    positivity
  · intro t p _
    have h : (stateAt middle final t).Permitted := by
      rcases t with _ | _ | _ | t
      · exact (by decide : preparation.Permitted)
      · exact (by decide : initial.Permitted)
      · exact middleLegal
      · exact finalLegal
    have ht := Profile.tree h p
    have hc : (((stateAt middle final t).count (p ++ [false]) : ℕ) : ℝ) +
        (((stateAt middle final t).count (p ++ [true]) : ℕ) : ℝ) ≤
          ((stateAt middle final t).count p : ℝ) := by exact_mod_cast ht
    dsimp [play, RespectsTree]
    linarith
  · intro p
    apply monotone_nat_of_le_succ
    intro t
    have h : (stateAt middle final t).Extends (stateAt middle final (t + 1)) := by
      rcases t with _ | _ | _ | t
      · exact (by decide : preparation.Extends initial)
      · exact middleGrows
      · exact finalGrows
      · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have ht := Profile.count_mono h p
    have hc : ((stateAt middle final t).count p : ℝ) ≤
        ((stateAt middle final (t + 1)).count p : ℝ) := by exact_mod_cast ht
    exact div_le_div_of_nonneg_right hc (by norm_num)
  · intro t p
    refine ⟨((stateAt middle final t).count p : ℚ) / 4, ?_⟩
    push_cast
    rfl

private abbrev parentBranch : Path := [false]
private abbrev otherBranch : Path := [true]
private abbrev subunit (b : Bool) : Path := [false, b]

private def oriented (other parent : ℕ) (which : Bool) (growing waiting : ℕ) : Profile :=
  if which then ⟨other, parent, waiting, growing⟩ else ⟨other, parent, growing, waiting⟩

private theorem oriented_good {other parent growing waiting : ℕ} (which : Bool)
    (hroot : other + parent ≤ 4) (hparent : growing + waiting ≤ parent) :
    (oriented other parent which growing waiting).Permitted := by
  cases which <;> simp [oriented, Profile.Permitted, hroot, Nat.add_comm waiting growing, hparent]

private theorem oriented_extends {a b x y a' b' x' y' : ℕ} (which : Bool)
    (ha : a ≤ a') (hb : b ≤ b') (hx : x ≤ x') (hy : y ≤ y') :
    (oriented a b which x y).Extends (oriented a' b' which x' y') := by
  cases which <;> simp [oriented, Profile.Extends, ha, hb, hx, hy]

private theorem initial_oriented (b : Bool) : oriented 0 2 b 1 1 = initial := by cases b <;> rfl

private theorem oriented_count_first (a b x y : ℕ) (e : Bool) :
    (oriented a b e x y).count (subunit e) = x := by cases e <;> rfl

private theorem oriented_count_second (a b x y : ℕ) (e : Bool) :
    (oriented a b e x y).count (subunit (!e)) = y := by cases e <;> rfl

private theorem oriented_count_parent (a b x y : ℕ) (e : Bool) :
    (oriented a b e x y).count parentBranch = b := by cases e <;> rfl

private theorem oriented_count_other (a b x y : ℕ) (e : Bool) :
    (oriented a b e x y).count otherBranch = a := by cases e <;> rfl

private theorem witnessAt {d : ℕ} {c : ℝ} {middle final : Profile}
    {F : ℕ → Path → Set ℝ} {t : ℕ} {p : Path} {length : ℕ}
    (V : ValidAllocation d c (play middle final) F) (hc : c < 3 / 2)
    (hp : p.length ≤ d) (hl : 0 < length)
    (count : (stateAt middle final t).count p = length) :
    Nonempty (GridWitness length (F t p)) :=
  grid_witness hc hl (V.pool t p hp) (by simpa [play, count] using V.witness t p hp)

private abbrev SameThrough (k : ℕ) (r r' : ℕ → Path → ℝ) : Prop :=
  ∀ s ≤ k, r s = r' s

private theorem common_initial (m n m' n' : Profile) :
    SameThrough 1 (play m n) (play m' n') := by
  intro s hs
  have hs' : s = 0 ∨ s = 1 := by omega
  rcases hs' with rfl | rfl <;> rfl

private theorem common_middle (m n n' : Profile) : SameThrough 2 (play m n) (play m n') := by
  intro s hs
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs' with rfl | rfl | rfl <;> rfl

private theorem past_subset {d : ℕ} {c : ℝ} {r r' : ℕ → Path → ℝ}
    {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ} {s t : ℕ} {p : Path}
    (on : Online A) (V : ValidAllocation d c r' (A r'))
    (same : SameThrough s r r') (ht : s ≤ t) (hp : p.length ≤ d) : A r s p ⊆ A r' t p := by
  rw [on r r' s same p]
  have hm : Monotone (fun k => A r' k p) :=
    monotone_nat_of_le_succ (fun k => V.grows k p hp)
  exact hm ht

private theorem other_disjoint {d : ℕ} {c : ℝ} {r : ℕ → Path → ℝ}
    {F : ℕ → Path → Set ℝ} {t : ℕ} {p : Path}
    (V : ValidAllocation d c r F) (hd : 2 ≤ d) (hp : p.length ≤ d)
    (hb : Below parentBranch p) : Disjoint (F t otherBranch) (F t p) := by
  have root : Disjoint (F t parentBranch) (F t otherBranch) :=
    V.siblings t [] (by change 0 < d; omega)
  exact root.symm.mono Subset.rfl (V.nested t parentBranch p hp hb)

private theorem leafBelow (which : Bool) : Below parentBranch (subunit which) := ⟨[which], rfl⟩

private theorem leaves_disjoint {d : ℕ} {c : ℝ} {r : ℕ → Path → ℝ}
    {F : ℕ → Path → Set ℝ} {t : ℕ}
    (V : ValidAllocation d c r F) (hd : 2 ≤ d) (which : Bool) :
    Disjoint (F t (subunit which)) (F t (subunit (!which))) := by
  have hs := V.siblings t parentBranch (by change 1 < d; omega)
  cases which
  · exact hs
  · exact hs.symm

private theorem playable_growth_gives_certificate {d : ℕ} {c : ℝ}
    {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ}
    (on : Online A) (valid : ∀ r, Legal d r → ValidAllocation d c r (A r))
    (hd : 2 ≤ d) (hc : c < 3 / 2) (which : Bool)
    (first : GridWitness 1 (A (play initial initial) 1 (subunit which)))
    (second : GridWitness 1 (A (play initial initial) 1 (subunit (!which))))
    (parent : GridWitness 2 (A (play initial initial) 1 parentBranch)) :
    CanGrow first.block second.block parent.block := by
  let middle := oriented 0 3 which 2 1
  let finalOther := oriented 1 3 which 2 1
  let finalSecond := oriented 0 4 which 2 2
  have legalM : middle.Permitted := oriented_good which (by decide) (by decide)
  have growsM : initial.Extends middle := by
    rw [← initial_oriented which]
    exact oriented_extends which (by decide) (by decide) (by decide) (by decide)
  have VO : ValidAllocation d c (play middle finalOther) (A (play middle finalOther)) := by
    apply valid _ (plays_legal d legalM ?_ growsM ?_)
    · exact oriented_good which (by decide) (by decide)
    · exact oriented_extends which (by decide) (by decide) (by decide) (by decide)
  have VS : ValidAllocation d c (play middle finalSecond) (A (play middle finalSecond)) := by
    apply valid _ (plays_legal d legalM ?_ growsM ?_)
    · exact oriented_good which (by decide) (by decide)
    · exact oriented_extends which (by decide) (by decide) (by decide) (by decide)
  have hd' : 1 ≤ d := by omega
  have oldO (p : Path) (hp : p.length ≤ d) :
      A (play initial initial) 1 p ⊆ A (play middle finalOther) 3 p :=
    past_subset on VO (common_initial _ _ _ _) (by decide) hp
  have midO (p : Path) (hp : p.length ≤ d) :
      A (play middle finalOther) 2 p ⊆ A (play middle finalOther) 3 p := VO.grows 2 p hp
  obtain ⟨nextFirst⟩ := witnessAt VO hc (t := 2) (p := subunit which) hd (by decide)
    (oriented_count_first 0 3 2 1 which)
  obtain ⟨nextParent⟩ := witnessAt VO hc (t := 2) (p := parentBranch) hd' (by decide)
    (oriented_count_parent 0 3 2 1 which)
  obtain ⟨oneOther⟩ := witnessAt VO hc (t := 3) (p := otherBranch) hd' (by decide)
    (oriented_count_other 1 3 2 1 which)
  obtain ⟨nextSecond⟩ := witnessAt VS hc (t := 3) (p := subunit (!which)) hd (by decide)
    (oriented_count_second 0 4 2 2 which)
  exact ⟨nextFirst.block, nextParent.block,
    nextFirst.separated second ((leaves_disjoint VO hd which).mono Subset.rfl
      (past_subset on VO (common_initial _ _ _ _) (by decide) hd)),
    ⟨oneOther.block,
      oneOther.separated first ((other_disjoint (p := subunit which) VO hd hd (leafBelow which)).mono
        Subset.rfl (oldO _ hd)),
      oneOther.separated second ((other_disjoint (p := subunit (!which)) VO hd hd (leafBelow (!which))).mono
        Subset.rfl (oldO _ hd)),
      oneOther.separated parent ((other_disjoint (p := parentBranch) VO hd hd' (below_refl parentBranch)).mono
        Subset.rfl (oldO _ hd')),
      oneOther.separated nextFirst ((other_disjoint (p := subunit which) VO hd hd (leafBelow which)).mono
        Subset.rfl (midO _ hd)),
      oneOther.separated nextParent ((other_disjoint (p := parentBranch) VO hd hd' (below_refl parentBranch)).mono
        Subset.rfl (midO _ hd'))⟩,
    ⟨nextSecond.block,
      nextSecond.separated first ((leaves_disjoint VS hd which).symm.mono Subset.rfl
        (past_subset on VS (common_initial _ _ _ _) (by decide) hd)),
      nextSecond.separated nextFirst ((leaves_disjoint VS hd which).symm.mono Subset.rfl
        (past_subset on VS (common_middle _ _ _) (by decide) hd))⟩⟩

private theorem direct_growth_certificate {d : ℕ} {c : ℝ}
    {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ}
    (on : Online A) (valid : ∀ r, Legal d r → ValidAllocation d c r (A r))
    (hd : 2 ≤ d) (hc : c < 3 / 2) (which : Bool)
    (waiting : GridWitness 1 (A (play initial initial) 1 (subunit (!which)))) :
    ∃ grown : Block 3, Separated grown waiting.block := by
  let middle := oriented 0 4 which 3 1
  have legalM : middle.Permitted := oriented_good which (by decide) (by decide)
  have growsM : initial.Extends middle := by
    rw [← initial_oriented which]
    exact oriented_extends which (by decide) (by decide) (by decide) (by decide)
  have V := valid _ (plays_legal d legalM legalM growsM ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)
  obtain ⟨grown⟩ := witnessAt V hc (t := 2) (p := subunit which) hd (by decide)
    (oriented_count_first 0 4 3 1 which)
  exact ⟨grown.block, grown.separated waiting ((leaves_disjoint V hd which).mono Subset.rfl
    (past_subset on V (common_initial _ _ _ _) (by decide) hd))⟩

/-- Three possible rounds of rational requests force capacity at least `3/2`
on every complete binary tree of depth at least two. -/
theorem three_halves_le_of_sufficient {d : ℕ} {c : ℝ} (hd : 2 ≤ d)
    (h : Sufficient d c) : (3 : ℝ) / 2 ≤ c := by
  by_contra! hc
  obtain ⟨A, on, valid⟩ := h
  let alone : Profile := ⟨2, 2, 1, 1⟩
  have base := valid _ (plays_legal d (middle := initial) (final := initial)
    (by decide) (by decide) (by decide) (by decide))
  have branch := valid _ (plays_legal d (middle := alone) (final := alone)
    (by decide) (by decide) (by decide) (by decide))
  have hd' : 1 ≤ d := by omega
  obtain ⟨first⟩ : Nonempty (GridWitness 1 (A (play initial initial) 1 (subunit false))) :=
    witnessAt base hc hd (by decide) rfl
  obtain ⟨second⟩ : Nonempty (GridWitness 1 (A (play initial initial) 1 (subunit true))) :=
    witnessAt base hc hd (by decide) rfl
  obtain ⟨parent⟩ : Nonempty (GridWitness 2 (A (play initial initial) 1 parentBranch)) :=
    witnessAt base hc hd' (by decide) rfl
  obtain ⟨other⟩ : Nonempty (GridWitness 2 (A (play alone alone) 2 otherBranch)) :=
    witnessAt branch hc hd' (by decide) rfl
  have old (p : Path) (hp : p.length ≤ d) : A (play initial initial) 1 p ⊆ A (play alone alone) 2 p :=
    past_subset on branch (common_initial _ _ _ _) (by decide) hp
  apply no_five_cell_certificate
  refine ⟨first.block, second.block, parent.block, first.separated second (leaves_disjoint base hd false),
    ⟨other.block, ?_, ?_, ?_⟩,
    direct_growth_certificate on valid hd hc false second,
    direct_growth_certificate on valid hd hc true first,
    playable_growth_gives_certificate on valid hd hc false first second parent,
    playable_growth_gives_certificate on valid hd hc true second first parent⟩
  · exact other.separated first ((other_disjoint (p := subunit false) branch hd hd (leafBelow false)).mono
      Subset.rfl (old _ hd))
  · exact other.separated second ((other_disjoint (p := subunit true) branch hd hd (leafBelow true)).mono
      Subset.rfl (old _ hd))
  · exact other.separated parent ((other_disjoint (p := parentBranch) branch hd hd' (below_refl parentBranch)).mono
      Subset.rfl (old _ hd'))

end ResourceHierarchy
