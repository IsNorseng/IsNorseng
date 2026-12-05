import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Lattice

/-!
# Exact interval allocation at depth two

The online interval allocation problem of N. K. Vereshchagin has optimal
capacity two on the complete binary tree of depth two. The lower bound
comes from a three-client deletion argument followed by integer scaling.
Checked with Lean 4.19.0 and Mathlib v4.19.0.
-/

open Finset Set
open scoped BigOperators

namespace ResourceHierarchy

abbrev Path := List Bool

/-- The complete binary tree consists of the paths of length at most `d`. -/
def Below (p q : Path) : Prop := ∃ tail, q = p ++ tail

theorem below_refl (p : Path) : Below p p := ⟨[], by simp⟩

theorem below_trans {a b c : Path} (hab : Below a b) (hbc : Below b c) : Below a c := by
  obtain ⟨s, rfl⟩ := hab
  obtain ⟨t, rfl⟩ := hbc
  exact ⟨s ++ t, by simp [List.append_assoc]⟩

theorem siblings_no_common_descendant (p q : Path)
    (hl : Below (p ++ [false]) q) (hr : Below (p ++ [true]) q) : False := by
  obtain ⟨s, hs⟩ := hl
  obtain ⟨t, ht⟩ := hr
  have h : p ++ (false :: s) = p ++ (true :: t) := by
    simpa [List.append_assoc] using hs.symm.trans ht
  have he := List.append_cancel_left h
  cases he

def Layer : ℕ → Finset Path
  | 0 => {[]}
  | n + 1 => (Layer n).image (false :: ·) ∪ (Layer n).image (true :: ·)

theorem mem_layer (p : Path) (n : ℕ) : p ∈ Layer n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [Layer]
  | succ n ih =>
    cases p with
    | nil => simp [Layer]
    | cons b q => cases b <;> simp [Layer, ih, Finset.mem_image, eq_comm]

def Nodes (d : ℕ) : Finset Path := (Finset.range d).biUnion fun n => Layer (n + 1)

theorem mem_nodes (p : Path) (d : ℕ) : p ∈ Nodes d ↔ p ≠ [] ∧ p.length ≤ d := by
  simp only [Nodes, Finset.mem_biUnion, Finset.mem_range, mem_layer]
  constructor
  · rintro ⟨n, hn, hp⟩
    constructor
    · intro h; subst p; simp at hp
    · omega
  · rintro ⟨hne, hle⟩
    cases p with
    | nil => contradiction
    | cons b q =>
      refine ⟨q.length, ?_, rfl⟩
      simpa using hle

def Nonnegative (r : Path → ℝ) : Prop := ∀ p, 0 ≤ r p

def RespectsTree (d : ℕ) (r : Path → ℝ) : Prop :=
  ∀ p, p.length < d → r (p ++ [false]) + r (p ++ [true]) ≤ r p

structure Legal (d : ℕ) (r : ℕ → Path → ℝ) : Prop where
  root : ∀ t, r t [] = 1
  nonnegative : ∀ t, Nonnegative (r t)
  tree : ∀ t, RespectsTree d (r t)
  growth : ∀ p, Monotone (fun t => r t p)
  rational : ∀ t p, ∃ q : ℚ, r t p = (q : ℝ)

/-- `Online` requires that the allocation after round `t` depends only on
the request vectors through `t`. The first supplied vector is round zero. -/
def Online (A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ) : Prop :=
  ∀ r r' t, (∀ s ≤ t, r s = r' s) → ∀ p, A r t p = A r' t p

structure ValidAllocation (d : ℕ) (c : ℝ) (r : ℕ → Path → ℝ)
    (A : ℕ → Path → Set ℝ) : Prop where
  root : ∀ t, A t [] = Ioo 0 c
  pool : ∀ t p, p.length ≤ d → A t p ⊆ Ioo 0 c
  nested : ∀ t p q, q.length ≤ d → Below p q → A t q ⊆ A t p
  siblings : ∀ t p, p.length < d → Disjoint (A t (p ++ [false])) (A t (p ++ [true]))
  grows : ∀ t p, p.length ≤ d → A t p ⊆ A (t + 1) p
  witness : ∀ t p, p.length ≤ d → ∃ a, Ioo a (a + r t p) ⊆ A t p

def Sufficient (d : ℕ) (c : ℝ) : Prop :=
  ∃ A, Online A ∧ ∀ r, Legal d r → ValidAllocation d c r (A r)

end ResourceHierarchy open Set

namespace ResourceHierarchy

private def bucketStart (b : Bool) : ℝ := if b then 1 else 0

private def depthTwo (c : ℝ) (r : ℕ → Path → ℝ) (t : ℕ) : Path → Set ℝ
  | [] => Ioo 0 c
  | [b] => Ioo (bucketStart b) (bucketStart b + 1)
  | b :: false :: _ => Ioo (bucketStart b) (bucketStart b + r t [b, false])
  | b :: true :: _ => Ioo (bucketStart b + 1 - r t [b, true]) (bucketStart b + 1)

/-- At depth two, give each child of the root its own unit interval.
Within that interval, its two children grow inward from the endpoints. -/
theorem sufficient_depth_two (c : ℝ) (hc : 2 ≤ c) : Sufficient 2 c := by
  refine ⟨depthTwo c, ?_, ?_⟩
  · intro r r' t h p
    cases p with
    | nil => rfl
    | cons b q =>
      cases q with
      | nil => rfl
      | cons a q => cases a <;> simp [depthTwo, h t le_rfl]
  intro r hr
  have topSum (t : ℕ) : r t [false] + r t [true] ≤ 1 := by
    simpa [hr.root t] using hr.tree t [] (by decide)
  have firstBound (t : ℕ) (b : Bool) : r t [b] ≤ 1 := by
    cases b
    · linarith [topSum t, hr.nonnegative t [true]]
    · linarith [topSum t, hr.nonnegative t [false]]
  have childSum (t : ℕ) (b : Bool) : r t [b, false] + r t [b, true] ≤ 1 := by
    exact (hr.tree t [b] (by simp)).trans (firstBound t b)
  have inBucket (t : ℕ) (b : Bool) (p : Path) : depthTwo c r t (b :: p) ⊆
      Ioo (bucketStart b) (bucketStart b + 1) := by
    cases p with
    | nil => exact Subset.rfl
    | cons a q =>
      cases a
      · exact Ioo_subset_Ioo le_rfl (by linarith [childSum t b, hr.nonnegative t [b, true]])
      · exact Ioo_subset_Ioo (by linarith [childSum t b, hr.nonnegative t [b, false]]) le_rfl
  have inPool (t : ℕ) (p : Path) : depthTwo c r t p ⊆ Ioo 0 c := by
    cases p with
    | nil => exact Subset.rfl
    | cons b q =>
      refine (inBucket t b q).trans (Ioo_subset_Ioo ?_ ?_)
      · cases b <;> norm_num [bucketStart]
      · cases b <;> norm_num [bucketStart] <;> linarith
  refine ⟨fun _ => rfl, fun t p _ => inPool t p, ?_, ?_, ?_, ?_⟩
  · intro t p q hq hb
    obtain ⟨tail, rfl⟩ := hb
    cases p with
    | nil => simpa [depthTwo] using inPool t tail
    | cons b p =>
      cases p with
      | nil => exact inBucket t b tail
      | cons a p =>
        have htail : tail.length = 0 := by
          simp only [List.length_append, List.length_cons] at hq
          omega
        obtain rfl := List.length_eq_zero_iff.mp htail
        simp
  · intro t p hp
    apply Set.disjoint_left.mpr
    intro x hx hy
    cases p with
    | nil =>
      simp [depthTwo, bucketStart] at hx hy
      linarith [hx.2, hy.1]
    | cons b p =>
      have hp0 : p.length = 0 := by simp at hp; omega
      obtain rfl := List.length_eq_zero_iff.mp hp0
      change x ∈ Ioo (bucketStart b) (bucketStart b + r t [b, false]) at hx
      change x ∈ Ioo (bucketStart b + 1 - r t [b, true]) (bucketStart b + 1) at hy
      linarith [childSum t b, hx.2, hy.1]
  · intro t p _
    cases p with
    | nil => exact Subset.rfl
    | cons b p =>
      cases p with
      | nil => exact Subset.rfl
      | cons a p =>
        cases a
        · exact Ioo_subset_Ioo le_rfl (add_le_add_left (hr.growth [b, false] (Nat.le_succ t)) _)
        · exact Ioo_subset_Ioo (sub_le_sub_left (hr.growth [b, true] (Nat.le_succ t)) _) le_rfl
  · intro t p hp
    cases p with
    | nil => exact ⟨0, by simpa [depthTwo, hr.root t] using (Ioo_subset_Ioo le_rfl (by linarith : 1 ≤ c))⟩
    | cons b p =>
      cases p with
      | nil =>
        exact ⟨bucketStart b, Ioo_subset_Ioo le_rfl (add_le_add_left (firstBound t b) _)⟩
      | cons a p =>
        have hp0 : p.length = 0 := by
          simp only [List.length_cons] at hp
          omega
        obtain rfl := List.length_eq_zero_iff.mp hp0
        cases a
        · exact ⟨bucketStart b, Subset.rfl⟩
        · exact ⟨bucketStart b + 1 - r t [b, true], by simp [depthTwo]⟩

end ResourceHierarchy namespace ResourceHierarchy.Flat

abbrev Client := Fin 3
abbrev Demands := Client → ℕ
abbrev Ownership := Client → Set ℕ

def Block (start length : ℕ) : Set ℕ := {i | start ≤ i ∧ i < start + length}

structure ValidGrid (capacity : ℕ) (r : Demands) (S : Ownership) : Prop where
  pool : ∀ i x, x ∈ S i → x < capacity
  separate : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  witness : ∀ i, ∃ first, first + r i ≤ capacity ∧ Block first (r i) ⊆ S i

def bump (r : Demands) (i : Client) : Demands := Function.update r i (r i + 1)

def Winning (capacity : ℕ) : ℕ → Demands → Ownership → Prop
  | 0, r, S => ValidGrid capacity r S
  | remaining + 1, r, S => ValidGrid capacity r S ∧
      ∀ i, ∃ U, (∀ j, S j ⊆ U j) ∧ Winning capacity remaining (bump r i) U

theorem Winning.valid {capacity n : ℕ} {r : Demands} {S : Ownership}
    (h : Winning capacity n r S) : ValidGrid capacity r S := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

end ResourceHierarchy.Flat open Set

namespace ResourceHierarchy.FiniteGame

def block (start length : ℕ) : ℕ := (2 ^ length - 1) <<< start

def Cell (budget : ℕ) (S : Set ℝ) (i : ℕ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ⌊a * (budget : ℝ)⌋₊ = i ∧
    Ioo a (a + 1 / (budget : ℝ)) ⊆ S

def Supports (budget : ℕ) (S : Set ℝ) (mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → Cell budget S i

theorem scaled_end {budget length : ℕ} (hk : 0 < budget) (a : ℝ) :
    (a + (length : ℝ) / (budget : ℝ)) * (budget : ℝ) = a * budget + length := by
  rw [add_mul, div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]

theorem separated_cells {budget i : ℕ} (hk : 0 < budget) {S T : Set ℝ}
    (hd : Disjoint S T) (hS : Cell budget S i) (hT : Cell budget T i) : False := by
  have hkr : (0 : ℝ) < budget := by exact_mod_cast hk
  obtain ⟨a, ha, hf, hs⟩ := hS
  obtain ⟨b, hb, hg, ht⟩ := hT
  have hsep := Set.Ioo_disjoint_Ioo.mp (hd.mono hs ht)
  have hpos : (0 : ℝ) < 1 / budget := one_div_pos.mpr hkr
  have h : a + 1 / (budget : ℝ) ≤ b ∨ b + 1 / (budget : ℝ) ≤ a := by
    rw [min_le_iff] at hsep
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at hsep
      rcases hsep with h | h
      · exact Or.inl h
      · linarith
    · rw [max_eq_left hba] at hsep
      rcases hsep with h | h
      · linarith
      · exact Or.inr h
  rcases h with h | h
  · have h' := Nat.floor_le_floor (mul_le_mul_of_nonneg_right h hkr.le)
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      scaled_end hk, Nat.floor_add_natCast (mul_nonneg ha hkr.le), hf, hg] at h'
    omega
  · have h' := Nat.floor_le_floor (mul_le_mul_of_nonneg_right h hkr.le)
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      scaled_end hk, Nat.floor_add_natCast (mul_nonneg hb hkr.le), hf, hg] at h'
    omega

theorem supported_block {capacity budget length : ℕ} {c : ℝ} {S : Set ℝ}
    (hk : 0 < budget) (hl : 0 < length) (hc : c * (budget : ℝ) < capacity + 1)
    (hpool : S ⊆ Ioo 0 c)
    (hex : ∃ a, Ioo a (a + (length : ℝ) / (budget : ℝ)) ⊆ S) :
    ∃ first, first + length ≤ capacity ∧ Supports budget S (block first length) := by
  obtain ⟨a, ha⟩ := hex
  have hkr : (0 : ℝ) < budget := by exact_mod_cast hk
  have hlr : (0 : ℝ) < length := by exact_mod_cast hl
  have hpos : 0 < (length : ℝ) / (budget : ℝ) := div_pos hlr hkr
  obtain ⟨ha0, ha1⟩ := (Set.Ioo_subset_Ioo_iff (by linarith)).mp (ha.trans hpool)
  have hsc := mul_nonneg ha0 hkr.le
  refine ⟨⌊a * (budget : ℝ)⌋₊, ?_, ?_⟩
  · have hp := (mul_le_mul_of_nonneg_right ha1 hkr.le).trans_lt hc
    rw [scaled_end hk] at hp
    have hp' : ⌊a * (budget : ℝ) + length⌋₊ < capacity + 1 :=
      (Nat.floor_lt (show 0 ≤ a * (budget : ℝ) + length by positivity)).2 (by simpa using hp)
    rw [Nat.floor_add_natCast hsc] at hp'
    omega
  · intro i hi
    simp only [block, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq] at hi
    let j := i - ⌊a * (budget : ℝ)⌋₊
    have hj : j < length := hi.2
    have hfloor : ⌊(a + (j : ℝ) / (budget : ℝ)) * (budget : ℝ)⌋₊ = i := by
      rw [scaled_end hk, Nat.floor_add_natCast hsc]
      exact Nat.add_sub_of_le hi.1
    refine ⟨a + (j : ℝ) / (budget : ℝ), by positivity, hfloor, ?_⟩
    apply (Set.Ioo_subset_Ioo ?_ ?_).trans ha
    · exact le_add_of_nonneg_right (by positivity)
    · have hjr : (j : ℝ) + 1 ≤ length := by exact_mod_cast hj
      have hdiv := div_le_div_of_nonneg_right hjr hkr.le
      rw [add_div] at hdiv
      linarith

structure Request where
  a : ℕ
  b : ℕ
  q : ℕ

def Request.total (r : Request) : ℕ := r.a + r.b + r.q

def Request.precedes (r s : Request) : Prop := r.a ≤ s.a ∧ r.b ≤ s.b ∧ r.q ≤ s.q

theorem Request.precedes_refl (r : Request) : r.precedes r := ⟨le_rfl, le_rfl, le_rfl⟩

theorem Request.precedes_trans {r s t : Request} (h : r.precedes s) (h' : s.precedes t) :
    r.precedes t := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

def Request.count (budget : ℕ) (r : Request) : Path → ℕ
  | [] => budget
  | [false] => r.a + r.b
  | [true] => r.q
  | [false, false] => r.a
  | [false, true] => r.b
  | _ => 0

theorem Request.count_mono {r s : Request} (h : r.precedes s) (budget : ℕ) (p : Path) :
    r.count budget p ≤ s.count budget p := by
  rcases h with ⟨ha, hb, hq⟩
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · rfl
  · cases x <;> simp [Request.count, add_le_add ha hb, hq]
  · cases x <;> cases y <;> simp [Request.count, ha, hb]
  · cases x <;> cases y <;> simp [Request.count]

theorem Request.count_tree {r : Request} {budget : ℕ} (hb : r.total ≤ budget) (p : Path) :
    r.count budget (p ++ [false]) + r.count budget (p ++ [true]) ≤ r.count budget p := by
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · exact hb
  · cases x <;> simp [Request.count]
  · cases x <;> cases y <;> simp [Request.count]
  · cases x <;> cases y <;> simp [Request.count]

structure ValidHistory (budget : ℕ) (history : ℕ → Request) : Prop where
  budget_ok : ∀ t, (history t).total ≤ budget
  grows : ∀ s t, s ≤ t → (history s).precedes (history t)

noncomputable def play (budget : ℕ) (history : ℕ → Request) (t : ℕ) (p : Path) : ℝ :=
  ((history t).count budget p : ℝ) / (budget : ℝ)

theorem play_legal {budget d : ℕ} {history : ℕ → Request} (hk : 0 < budget)
    (hh : ValidHistory budget history) : Legal d (play budget history) := by
  have hkr : (0 : ℝ) < budget := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [play, Request.count, hkr.ne']
  · intro t p
    unfold play
    positivity
  · intro t p _
    have hh' := (history t).count_tree (hh.budget_ok t) p
    unfold play
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh') hkr.le
  · intro p s t hst
    have hh' := Request.count_mono (hh.grows s t hst) budget p
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh') hkr.le
  · intro t p
    refine ⟨((history t).count budget p : ℚ) / budget, ?_⟩
    push_cast
    rfl

def nextHistory (history : ℕ → Request) (t : ℕ) (r : Request) (u : ℕ) : Request :=
  if u ≤ t then history u else r

theorem nextHistory_legal {budget t : ℕ} {history : ℕ → Request} (hh : ValidHistory budget history)
    {r : Request} (hr : r.total ≤ budget) (hg : (history t).precedes r) :
    ValidHistory budget (nextHistory history t r) := by
  constructor
  · intro s
    unfold nextHistory
    split
    · exact hh.budget_ok s
    · exact hr
  · intro s u hsu
    by_cases hu : u ≤ t
    · simp only [nextHistory, if_pos hu, if_pos (hsu.trans hu)]
      exact hh.grows s u hsu
    · simp only [nextHistory, if_neg hu]
      split
      · rename_i hs
        exact Request.precedes_trans (hh.grows s t hs) hg
      · exact r.precedes_refl

structure Local (budget : ℕ) (c : ℝ) (r : Request) (S : Path → Set ℝ) : Prop where
  pool : ∀ path, path.length ≤ 2 → S path ⊆ Ioo 0 c
  witness : ∀ path, path.length ≤ 2 → ∃ x, Ioo x (x + (r.count budget path : ℝ) / budget) ⊆ S path
  left_sub : S [false, false] ⊆ S [false]
  right_sub : S [false, true] ⊆ S [false]
  apart : Disjoint (S [false, false]) (S [false, true])
  apart_top : Disjoint (S [false]) (S [true])

theorem local_of_valid {budget d t : ℕ} (hd : 2 ≤ d) {c : ℝ} {history : ℕ → Request}
    {A : ℕ → Path → Set ℝ} (hv : ValidAllocation d c (play budget history) A) :
    Local budget c (history t) (A t) := by
  refine ⟨fun path h => hv.pool t path (h.trans hd), fun path h => hv.witness t path (h.trans hd),
    hv.nested t [false] [false, false] hd ⟨[false], rfl⟩,
    hv.nested t [false] [false, true] hd ⟨[true], rfl⟩, ?_, ?_⟩
  · exact hv.siblings t [false] (by simp; omega)
  · exact hv.siblings t [] (by simp; omega)

end ResourceHierarchy.FiniteGame open Set

namespace ResourceHierarchy.Flat

open FiniteGame (Cell Request ValidHistory play play_legal nextHistory nextHistory_legal Local local_of_valid)

private theorem client_cases (i : Client) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

def clientPath (i : Client) : Path :=
  if i = 0 then [false, false] else if i = 1 then [false, true] else [true]

theorem clientPath_length (i : Client) : (clientPath i).length ≤ 2 := by
  rcases client_cases i with rfl | rfl | rfl <;> decide

def flatRequest (r : Demands) : Request := ⟨r 0, r 1, r 2⟩

theorem flatRequest_count (K : ℕ) (r : Demands) (i : Client) :
    (flatRequest r).count K (clientPath i) = r i := by
  rcases client_cases i with rfl | rfl | rfl <;> rfl

theorem flatRequest_bump (r : Demands) (i : Client) :
    (flatRequest r).precedes (flatRequest (bump r i)) ∧
    (flatRequest (bump r i)).total = (flatRequest r).total + 1 := by
  rcases client_cases i with rfl | rfl | rfl <;>
    simp [flatRequest, bump, Request.precedes, Request.total] <;> omega

def gridOwners (C K : ℕ) (S : Path → Set ℝ) : Ownership :=
  fun i => {x | x < C ∧ Cell K (S (clientPath i)) x}

theorem gridOwners_mono (C K : ℕ) {S T : Path → Set ℝ}
    (h : ∀ i : Client, S (clientPath i) ⊆ T (clientPath i)) (i : Client) :
    gridOwners C K S i ⊆ gridOwners C K T i := by
  rintro x ⟨hx, a, ha, hf, hi⟩
  exact ⟨hx, a, ha, hf, hi.trans (h i)⟩

theorem local_clients_disjoint {K : ℕ} {c : ℝ} {r : Request} {S : Path → Set ℝ}
    (h : Local K c r S) {i j : Client} (hne : i ≠ j) : Disjoint (S (clientPath i)) (S (clientPath j)) := by
  have hAQ := h.apart_top.mono h.left_sub (Subset.rfl : S [true] ⊆ S [true])
  have hBQ := h.apart_top.mono h.right_sub (Subset.rfl : S [true] ⊆ S [true])
  rcases client_cases i with rfl | rfl | rfl <;> rcases client_cases j with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact h.apart
  · exact hAQ
  · exact h.apart.symm
  · exact False.elim (hne rfl)
  · exact hBQ
  · exact hAQ.symm
  · exact hBQ.symm
  · exact False.elim (hne rfl)

theorem gridOwners_valid {C K : ℕ} {c : ℝ} (hK : 0 < K)
    (hc : c * (K : ℝ) < C + 1) {r : Demands} {S : Path → Set ℝ}
    (h : Local K c (flatRequest r) S) : ValidGrid C r (gridOwners C K S) := by
  constructor
  · intro i x hx
    exact hx.1
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact FiniteGame.separated_cells hK (local_clients_disjoint h hne) hx.2 hy.2
  · intro i
    by_cases hz : r i = 0
    · exact ⟨0, by simp [hz], by simp [hz, Block]⟩
    have hex := h.witness (clientPath i) (clientPath_length i)
    rw [flatRequest_count] at hex
    obtain ⟨first, hf, hs⟩ := FiniteGame.supported_block hK (Nat.pos_of_ne_zero hz) hc
      (h.pool (clientPath i) (clientPath_length i)) hex
    refine ⟨first, hf, ?_⟩
    intro x hx
    change first ≤ x ∧ x < first + r i at hx
    refine ⟨hx.2.trans_le hf, hs x ?_⟩
    simp [FiniteGame.block, hx.1, show x - first < r i by omega]

theorem flat_winning_of_simulation {C K d : ℕ} {c : ℝ} (hK : 0 < K) (hd : 2 ≤ d)
    (hc : c * (K : ℝ) < C + 1) {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ}
    (ho : Online A) (hsafe : ∀ r, Legal d r → ValidAllocation d c r (A r)) :
    ∀ remaining t r history, ValidHistory K history → history t = flatRequest r →
      (flatRequest r).total + remaining ≤ K →
      Winning C remaining r (gridOwners C K (A (play K history) t)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro t r history hh hnow _
    have hv := local_of_valid (t := t) hd (hsafe _ (play_legal hK hh))
    rw [hnow] at hv
    exact gridOwners_valid hK hc hv
  | succ remaining ih =>
    intro t r history hh hnow hbudget
    have hv := local_of_valid (t := t) hd (hsafe _ (play_legal hK hh))
    rw [hnow] at hv
    refine ⟨gridOwners_valid hK hc hv, ?_⟩
    intro i
    let req := flatRequest (bump r i)
    obtain ⟨hg, hinc⟩ := flatRequest_bump r i
    have hlimit : req.total + remaining ≤ K := by
      dsimp only [req]
      omega
    let extended := nextHistory history t req
    have hh' : ValidHistory K extended :=
      nextHistory_legal hh (by omega) (hnow.symm ▸ hg)
    have hnext : extended (t+1) = req := by
      simp [extended, nextHistory, Nat.not_succ_le_self]
    refine ⟨gridOwners C K (A (play K extended) (t+1)), ?_,
      ih (t+1) (bump r i) extended hh' hnext hlimit⟩
    apply gridOwners_mono
    intro j
    have hprefix := ho (play K history) (play K extended) t (by
      intro s hs
      funext path
      simp [play, extended, nextHistory, hs])
    rw [hprefix (clientPath j)]
    exact (hsafe _ (play_legal hK hh')).grows t (clientPath j) ((clientPath_length j).trans hd)

theorem starts_from_sufficient {C K d : ℕ} {c : ℝ} (hK : 3 ≤ K) (hd : 2 ≤ d)
    (hc : c * (K : ℝ) < C + 1) (hs : Sufficient d c) :
    ∃ S, Winning C (K - 3) (fun _ => 1) S := by
  obtain ⟨A, ho, hsafe⟩ := hs
  let r : Demands := fun _ => 1
  let h : ℕ → Request := fun _ => flatRequest r
  have he : (flatRequest r).total = 3 := rfl
  have hh : ValidHistory K h := ⟨fun _ => he ▸ hK, fun _ _ _ => Request.precedes_refl _⟩
  exact ⟨_, flat_winning_of_simulation (by omega) hd hc ho hsafe (K - 3) 0 r h hh rfl (by omega)⟩

end ResourceHierarchy.Flat open scoped BigOperators

namespace ResourceHierarchy

theorem two_le_from_flat_capacity {d : ℕ} {c : ℝ} (hd : 2 ≤ d) (hs : Sufficient d c)
    (hflat : ∀ C R S, Flat.Winning C R (fun _ => 1) S → 3 + 2 * R ≤ C) : 2 ≤ c := by
  by_contra! hc
  have hpos : 0 < 2 - c := sub_pos.mpr hc
  obtain ⟨K, hk⟩ := exists_nat_gt (max (3 : ℝ) (3 / (2-c)))
  have hk₀ : 3 ≤ K := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hk₁ : 3 / (2 - c) < (K : ℝ) := (le_max_right _ _).trans_lt hk
  have hlarge := (div_lt_iff₀ hpos).mp hk₁
  let C := 2 * K - 4
  have hclose : c * (K : ℝ) < C + 1 := by
    have hnat : 4 ≤ 2 * K := by omega
    dsimp [C]
    rw [Nat.cast_sub hnat]
    push_cast
    nlinarith
  obtain ⟨S, hS⟩ := Flat.starts_from_sufficient hk₀ hd hclose hs
  have hh := hflat _ _ _ hS
  dsimp [C] at hh
  omega

theorem exact_depth_two_of_flat (c : ℝ)
    (hflat : ∀ C R S, Flat.Winning C R (fun _ => 1) S → 3 + 2 * R ≤ C) :
    Sufficient 2 c ↔ 2 ≤ c :=
  ⟨fun h => two_le_from_flat_capacity le_rfl h hflat, sufficient_depth_two c⟩

end ResourceHierarchy

namespace ResourceHierarchy.Compression

/-- A discrete half-open interval of cells. -/
def Block (start length : ℕ) : Set ℕ := {i | start ≤ i ∧ i < start + length}

def Outside (start length : ℕ) : Set ℕ := {i | i < start ∨ start + length ≤ i}

def contract (start length x : ℕ) : ℕ :=
  if x < start then x else if x < start + length then start else x - length

def expand (start length y : ℕ) : ℕ := if y < start then y else y + length

theorem contract_before {a j x : ℕ} (h : x ≤ a) : contract a j x = x := by
  by_cases hl : x < a
  · simp [contract, hl]
  · have he : x = a := by omega
    subst x
    by_cases hj : j = 0
    · simp [contract, hj]
    · simp [contract, show a < a + j by omega]

theorem contract_after {a j x : ℕ} (h : a + j ≤ x) : contract a j x = x - j := by
  simp [contract, show ¬x < a by omega, show ¬x < a + j by omega]

theorem contract_le_expand (a j x y : ℕ) : contract a j x ≤ y ↔ x ≤ expand a j y := by
  unfold contract expand
  by_cases h₁ : x < a <;> by_cases h₂ : x < a+j <;> by_cases h₃ : y < a <;>
    simp [h₁, h₂, h₃] <;> omega

theorem contract_monotone (a j : ℕ) : Monotone (contract a j) := by
  intro x y hxy
  have h := (contract_le_expand a j y (contract a j y)).mp le_rfl
  exact (contract_le_expand a j x (contract a j y)).mpr (hxy.trans h)

theorem contract_le_self (a j x : ℕ) : contract a j x ≤ x := by
  unfold contract
  by_cases h₁ : x < a <;> by_cases h₂ : x < a+j <;> simp [h₁,h₂]
  all_goals omega

theorem self_sub_le_contract (a j x : ℕ) : x - j ≤ contract a j x := by
  unfold contract
  by_cases h₁ : x < a <;> by_cases h₂ : x < a+j <;> simp [h₁,h₂]
  all_goals omega

theorem expand_outside (a j y : ℕ) : expand a j y ∈ Outside a j := by
  unfold expand Outside
  split <;> change ( _ < a ∨ a + j ≤ _) <;> omega

theorem contract_expand (a j y : ℕ) : contract a j (expand a j y) = y := by
  by_cases h : y < a
  · rw [expand, if_pos h, contract_before h.le]
  · rw [expand, if_neg h, contract_after (by omega)]
    omega

theorem expand_contract {a j x : ℕ} (hx : x ∈ Outside a j) :
    expand a j (contract a j x) = x := by
  rcases hx with hx | hx
  · rw [contract_before hx.le, expand, if_pos hx]
  · rw [contract_after hx, expand, if_neg (by omega)]
    omega

theorem contract_block_image (a j s n : ℕ) :
    contract a j '' (Block s n ∩ Outside a j) =
      Block (contract a j s) (contract a j (s + n) - contract a j s) := by
  have hse := contract_monotone a j (show s ≤ s + n by omega)
  ext y
  change (∃ x, ((s ≤ x ∧ x < s + n) ∧ x ∈ Outside a j) ∧ contract a j x = y) ↔
    contract a j s ≤ y ∧ y < contract a j s + (contract a j (s + n) - contract a j s)
  rw [Nat.add_sub_of_le hse, contract_le_expand, ← Nat.not_le, contract_le_expand, Nat.not_le]
  constructor
  · rintro ⟨x, ⟨hx, ho⟩, rfl⟩
    simpa only [expand_contract ho] using hx
  · intro hy
    exact ⟨expand a j y, ⟨hy, expand_outside a j y⟩, contract_expand a j y⟩

theorem contract_length_lower (a j s n : ℕ) :
    n - j ≤ contract a j (s + n) - contract a j s := by
  have h₁ := self_sub_le_contract a j (s + n)
  have h₂ := contract_le_self a j s
  omega

theorem contract_length_exact {a j s n : ℕ} (hd : Disjoint (Block s n) (Block a j)) :
    contract a j (s + n) - contract a j s = n := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hj : j = 0
  · subst j
    have h (x : ℕ) : contract a 0 x = x := by
      have h₁ := self_sub_le_contract a 0 x
      have h₂ := contract_le_self a 0 x
      omega
    rw [h, h]
    omega
  have hc : s + n ≤ a ∨ a + j ≤ s := by
    by_contra h
    push_neg at h
    have hs : max s a ∈ Block s n := by
      change s ≤ max s a ∧ max s a < s + n
      rw [max_lt_iff]
      exact ⟨le_max_left .., by omega, h.1⟩
    have ha : max s a ∈ Block a j := by
      change a ≤ max s a ∧ max s a < a + j
      rw [max_lt_iff]
      exact ⟨le_max_right .., h.2, by omega⟩
    exact Set.disjoint_left.mp hd hs ha
  rcases hc with hc | hc
  · rw [contract_before (show s ≤ a by omega), contract_before hc]
    omega
  · rw [contract_after hc, contract_after (show a + j ≤ s + n by omega)]
    omega

/-- The second deleted block starts at `b-j` after deleting the first one. -/
def contractTwo (a b j x : ℕ) : ℕ := contract (b - j) j (contract a j x)

def Remaining (a b j : ℕ) : Set ℕ := Outside a j ∩ Outside b j

theorem outside_second_iff {a b j x : ℕ} (hab : a + j ≤ b) (ho : x ∈ Outside a j) :
    contract a j x ∈ Outside (b - j) j ↔ x ∈ Outside b j := by
  change (contract a j x < b - j ∨ b - j + j ≤ contract a j x) ↔ (x < b ∨ b + j ≤ x)
  rcases ho with ho | ho
  · rw [contract_before ho.le]
    omega
  · rw [contract_after ho]
    omega

theorem contractTwo_monotone (a b j : ℕ) : Monotone (contractTwo a b j) :=
  (contract_monotone (b - j) j).comp (contract_monotone a j)

theorem contractTwo_injective_on {a b j : ℕ} (hab : a + j ≤ b) :
    Set.InjOn (contractTwo a b j) (Remaining a b j) := by
  intro x hx y hy hxy
  have hxs := (outside_second_iff hab hx.1).mpr hx.2
  have hys := (outside_second_iff hab hy.1).mpr hy.2
  unfold contractTwo at hxy
  have he₁ := congrArg (expand (b - j) j) hxy
  rw [expand_contract hxs, expand_contract hys] at he₁
  have he₂ := congrArg (expand a j) he₁
  rwa [expand_contract hx.1, expand_contract hy.1] at he₂

theorem contractTwo_images_disjoint {a b j : ℕ} (hab : a + j ≤ b) {S T : Set ℕ} (hd : Disjoint S T) :
    Disjoint (contractTwo a b j '' (S ∩ Remaining a b j))
      (contractTwo a b j '' (T ∩ Remaining a b j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, h₁⟩ ⟨y, hy, h₂⟩
  have he := contractTwo_injective_on hab hx.2 hy.2 (h₁.trans h₂.symm)
  exact Set.disjoint_left.mp hd hx.1 (he ▸ hy.1)

private theorem contractTwo_image_factor {a b j : ℕ} (hab : a + j ≤ b) (S : Set ℕ) :
    contractTwo a b j '' (S ∩ Remaining a b j) =
      contract (b - j) j '' ((contract a j '' (S ∩ Outside a j)) ∩ Outside (b - j) j) := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, h₁, h₂⟩, rfl⟩
    exact ⟨contract a j x, ⟨⟨x, ⟨hx, h₁⟩, rfl⟩, (outside_second_iff hab h₁).mpr h₂⟩, rfl⟩
  · rintro ⟨y, ⟨⟨x, ⟨hx, h₁⟩, rfl⟩, hy⟩, rfl⟩
    exact ⟨x, ⟨hx, h₁, (outside_second_iff hab h₁).mp hy⟩, rfl⟩

theorem contractTwo_block_image {a b j : ℕ} (hab : a + j ≤ b) (s n : ℕ) :
    contractTwo a b j '' (Block s n ∩ Remaining a b j) =
      Block (contractTwo a b j s) (contractTwo a b j (s + n) - contractTwo a b j s) := by
  have hse := contract_monotone a j (show s ≤ s + n by omega)
  rw [contractTwo_image_factor hab, contract_block_image, contract_block_image, Nat.add_sub_of_le hse]
  rfl

theorem contractTwo_capacity {a b j cap : ℕ} (hab : a + j ≤ b) (hcap : b + j ≤ cap) :
    contractTwo a b j '' (Block 0 cap ∩ Remaining a b j) = Block 0 (cap - 2 * j) := by
  rw [contractTwo_block_image hab]
  have hz : contractTwo a b j 0 = 0 := by
    unfold contractTwo
    rw [contract_before (Nat.zero_le a), contract_before (Nat.zero_le (b - j))]
  have he : contractTwo a b j cap = cap - 2 * j := by
    unfold contractTwo
    rw [contract_after (show a + j ≤ cap by omega), contract_after (show b - j + j ≤ cap - j by omega)]
    omega
  simp [hz, he]

private theorem contractTwo_length_left {a b j s n : ℕ} (hab : a+j ≤ b) (hsb : s+n ≤ b) :
    contractTwo a b j (s+n) - contractTwo a b j s = contract a j (s+n) - contract a j s := by
  have h₁ : contract a j (s+n) ≤ b-j := by
    simpa [contract_after hab] using contract_monotone a j hsb
  have h₂ := (contract_monotone a j (show s ≤ s+n by omega)).trans h₁
  unfold contractTwo
  rw [contract_before h₁, contract_before h₂]

private theorem contractTwo_length_right {a b j s n : ℕ} (has : a+j ≤ s) :
    contractTwo a b j (s+n) - contractTwo a b j s =
      contract (b-j) j ((s-j)+n) - contract (b-j) j (s-j) := by
  unfold contractTwo
  rw [contract_after has, contract_after (show a+j ≤ s+n by omega)]
  congr 2
  omega

theorem contractTwo_length_wall {a b j w s n : ℕ} (ha : a+j ≤ w) (hb : w < b)
    (hw : w ∉ Block s n) :
    n-j ≤ contractTwo a b j (s+n) - contractTwo a b j s := by
  change ¬ (s ≤ w ∧ w < s+n) at hw
  by_cases h : s+n ≤ w
  · rw [contractTwo_length_left (by omega) (by omega)]
    exact contract_length_lower a j s n
  · rw [contractTwo_length_right (by omega)]
    exact contract_length_lower (b-j) j (s-j) n

theorem contractTwo_length_exact {a b j s n : ℕ} (hj : 0 < j) (hab : a+j ≤ b)
    (h₁ : Disjoint (Block s n) (Block a j)) (h₂ : Disjoint (Block s n) (Block b j)) :
    contractTwo a b j (s+n) - contractTwo a b j s = n := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases h : s+n ≤ b
  · rw [contractTwo_length_left hab h, contract_length_exact h₁]
  · have hbs : b+j ≤ s := by
      by_contra hh
      have hs : max s b ∈ Block s n := ⟨le_max_left .., max_lt (by omega) (by omega)⟩
      have hb : max s b ∈ Block b j := ⟨le_max_right .., max_lt (by omega) (by omega)⟩
      exact Set.disjoint_left.mp h₂ hs hb
    rw [contractTwo_length_right (by omega), contract_after (show (b-j)+j ≤ (s-j)+n by omega),
      contract_after (show (b-j)+j ≤ s-j by omega)]
    omega

end ResourceHierarchy.Compression

open Set Finset
open scoped BigOperators

namespace ResourceHierarchy.Flat

private def grow (r : Demands) (i : Client) (n : ℕ) : Demands :=
  Function.update r i (r i + n)

private theorem grow_zero (r : Demands) (i : Client) : grow r i 0 = r := by
  funext k
  by_cases hk : k = i <;> simp [grow, hk]

private theorem grow_bump (r : Demands) (i : Client) (n : ℕ) :
    grow (bump r i) i n = grow r i (n + 1) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [grow, bump, Nat.add_assoc, Nat.add_comm 1 n]
  · simp [grow, bump, hk]

private theorem grow_trace {C R : ℕ} {r : Demands} {o : Ownership}
    (h : Winning C R r o) (i : Client) :
    ∃ O : ℕ → Ownership, O 0 = o ∧
      (∀ j ≤ R, Winning C (R-j) (grow r i j) (O j)) ∧
      (∀ j < R, ∀ k, O j k ⊆ O (j+1) k) := by
  induction R generalizing r o with
  | zero =>
    refine ⟨fun _ ↦ o, rfl, ?_, by omega⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa [grow_zero] using h
  | succ R ih =>
    obtain ⟨u, hou, hu⟩ := h.2 i
    obtain ⟨T, hT0, hT, hstep⟩ := ih hu
    let O : ℕ → Ownership | 0 => o | j+1 => T j
    refine ⟨O, rfl, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [O, grow_zero] using h
      | succ j =>
        have ht := hT j (by omega)
        rw [grow_bump] at ht
        simpa [O] using ht
    · intro j hj k
      cases j with
      | zero => simpa [O, hT0] using hou k
      | succ j => exact hstep j (by omega) k

private theorem trace_mono {R : ℕ} (O : ℕ → Ownership)
    (hs : ∀ j < R, ∀ k, O j k ⊆ O (j+1) k)
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ R) (k : Client) : O u k ⊆ O v k := by
  induction v with
  | zero =>
    have : u = 0 := by omega
    subst u
    exact Set.Subset.rfl
  | succ v ih =>
    by_cases ha : u = v+1
    · subst u; exact Set.Subset.rfl
    · exact (ih (by omega) (by omega)).trans (hs v (by omega) k)

private theorem block_before_of_start {a b u v : ℕ} (hb : 0 < v)
    (hstart : a ≤ b) (hsep : Disjoint (Block a u) (Block b v)) : a + u ≤ b := by
  by_contra! hn
  exact Set.disjoint_left.mp hsep (show b ∈ Block a u from ⟨hstart, hn⟩)
    (show b ∈ Block b v from ⟨le_rfl, by omega⟩)

private theorem order_three (b : Client → ℕ) (hinj : Function.Injective b) :
    ∃ i j k : Client, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ b i < b j ∧ b j < b k := by
  have h01 : b 0 ≠ b 1 := fun h ↦ (by decide : (0 : Client) ≠ 1) (hinj h)
  have h02 : b 0 ≠ b 2 := fun h ↦ (by decide : (0 : Client) ≠ 2) (hinj h)
  have h12 : b 1 ≠ b 2 := fun h ↦ (by decide : (1 : Client) ≠ 2) (hinj h)
  by_cases h1 : b 0 < b 1 <;> by_cases h2 : b 0 < b 2 <;> by_cases h3 : b 1 < b 2
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h1, h3⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h2, by omega⟩
  · omega
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h1⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h2⟩
  · omega
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h3, by omega⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem sum_three (r : Demands) {i j k : Client}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ a, r a = r i + r j + r k := by
  classical
  have hi : i ∉ ({j,k} : Finset Client) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset Client) := by simp [hjk]
  have hcard : ({i,j,k} : Finset Client).card = Fintype.card Client := by
    simp [Finset.card_insert_of_not_mem hi, Finset.card_insert_of_not_mem hj]
  have hall : ({i,j,k} : Finset Client) = Finset.univ := Finset.eq_univ_of_card _ hcard
  rw [← hall, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton]
  omega

private theorem separated_blocks {C : ℕ} {r : Demands} {o : Ownership}
    (hv : ValidGrid C r o) (hp : ∀ i, 0 < r i) :
    ∃ b : Client → ℕ, ∃ i j k : Client, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      b i + r i ≤ b j ∧ b j + r j ≤ b k ∧ b k + r k ≤ C ∧
      ∀ a, Block (b a) (r a) ⊆ o a := by
  choose b hb ho using hv.witness
  have hinj : Function.Injective b := by
    intro i j h
    by_contra hn
    have hm₁ : b i ∈ Block (b i) (r i) := ⟨le_rfl, by have := hp i; omega⟩
    have hm₂ : b i ∈ Block (b j) (r j) := ⟨h.ge, by have := hp j; omega⟩
    exact Set.disjoint_left.mp (hv.separate i j hn) (ho i hm₁) (ho j hm₂)
  obtain ⟨i, j, k, hij, hik, hjk, hij', hjk'⟩ := order_three b hinj
  refine ⟨b, i, j, k, hij, hik, hjk, ?_, ?_, hb k, ho⟩
  · exact block_before_of_start (hp j) hij'.le
      ((hv.separate i j hij).mono (ho i) (ho j))
  · exact block_before_of_start (hp k) hjk'.le
      ((hv.separate j k hjk).mono (ho j) (ho k))

private theorem block_either_side {a n x : ℕ} (h : x ∉ Block a n) :
    a + n ≤ x ∨ x < a := by
  change ¬(a ≤ x ∧ x < a+n) at h
  omega

private def fitsSide (left : Bool) (wall start len : ℕ) : Prop :=
  if left then start+len ≤ wall else wall < start

private theorem exists_wall {C R : ℕ} {r : Demands} {o : Ownership}
    (hv : ValidGrid C r o) (hp : ∀ i, 0 < r i) (hc : C < (∑ i, r i)+2*R) :
    ∃ i j : Client, ∃ wall a reach : ℕ, ∃ left : Bool,
      i ≠ j ∧ wall ∈ o j ∧ Block a (r i) ⊆ o i ∧ fitsSide left wall a (r i) ∧
      0 < reach ∧ reach ≤ R ∧
      ∀ first, first+r i+reach ≤ C → ¬ fitsSide left wall first (r i+reach) := by
  obtain ⟨b, i, j, k, hij, hik, hjk, hleft, hright, hcap, hb⟩ := separated_blocks hv hp
  have hsum := sum_three r hij hik hjk
  have hposj := hp j
  have hleftmem : b j ∈ o j := hb j ⟨le_rfl, by omega⟩
  have hrmem : b j+r j-1 ∈ o j := hb j ⟨by omega, by omega⟩
  by_cases hsplit : b j < r i + R
  · refine ⟨i,j,b j,b i,b j-r i+1,true,hij,hleftmem,hb i,hleft,by omega,by omega,?_⟩
    intro a _
    simp [fitsSide]
    omega
  · refine ⟨k,j,b j+r j-1,b k,C-(b j+r j)-r k+1,false,hjk.symm,hrmem,hb k,?_,by omega,by omega,?_⟩
    · simp [fitsSide]; omega
    · intro a ha
      simp [fitsSide]
      omega

private theorem block_mono_length {a n m : ℕ} (h : n ≤ m) : Block a n ⊆ Block a m := by
  intro x hx
  exact ⟨hx.1, hx.2.trans_le (Nat.add_le_add_left h _)⟩

/-- One recipient has to use two witnesses separated by a permanent wall. -/
private theorem forced_split {C R : ℕ} {r : Demands} {o : Ownership}
    (h : Winning C R r o) (hp : ∀ i, 0 < r i) (hc : C < (∑ i, r i)+2*R) :
    ∃ i b : Client, ∃ wall lo hi j : ℕ, ∃ u : Ownership,
      i ≠ b ∧ wall ∈ u b ∧ Block lo j ⊆ u i ∧ Block hi j ⊆ u i ∧
      lo+j ≤ wall ∧ wall < hi ∧ hi+j ≤ C ∧ 0 < j ∧ j ≤ R ∧
      Winning C (R-j) (grow r i j) u := by
  classical
  obtain ⟨i,b,wall,first,reach,left,hib,hwall,hfirst,hside,hreach,hreachR,hcannot⟩ :=
    exists_wall h.valid hp hc
  obtain ⟨O, hO0, hO, hstep⟩ := grow_trace h i
  have hval (n : ℕ) (hn : n ≤ R) := (hO n hn).valid
  have hwitness (n : ℕ) (hn : n ≤ R) : ∃ a, a+r i+n ≤ C ∧ Block a (r i+n) ⊆ O n i := by
    obtain ⟨a, hc, hs⟩ := (hval n hn).witness i
    exact ⟨a, by simpa [grow, Nat.add_assoc] using hc, by simpa [grow] using hs⟩
  let escapes (n : ℕ) := 0<n ∧ n≤R ∧ ∃ a, a+r i+n≤C ∧
    Block a (r i+n) ⊆ O n i ∧ ¬fitsSide left wall a (r i+n)
  have hext : ∃ n, escapes n := by
    obtain ⟨a, ha, hsub⟩ := hwitness reach hreachR
    exact ⟨reach,hreach,hreachR,a,ha,hsub,hcannot a ha⟩
  let j := Nat.find hext
  have hj : escapes j := Nat.find_spec hext
  obtain ⟨hjpos,hjR,new,hncap,hnsub,hnside⟩ := hj
  have oldWitness : ∃ a, Block a (r i+(j-1)) ⊆ O (j-1) i ∧ fitsSide left wall a (r i+(j-1)) := by
    by_cases hj1 : j=1
    · refine ⟨first, ?_, ?_⟩
      · simpa [hj1, hO0] using hfirst
      · simpa [hj1] using hside
    · obtain ⟨a,hacap,ha⟩ := hwitness (j-1) (by omega)
      refine ⟨a,ha,?_⟩
      by_contra hh
      exact (Nat.find_min hext (show j-1 < Nat.find hext by change j-1<j; omega))
        ⟨by omega, by omega, a, hacap, ha, hh⟩
  obtain ⟨old, hosub, hoside⟩ := oldWitness
  have hw : wall ∈ O j b := trace_mono O hstep (Nat.zero_le j) hjR b (by simpa [hO0] using hwall)
  have hol : Block old j ⊆ O j i :=
    (block_mono_length (by have := hp i; omega)).trans
      (hosub.trans (trace_mono O hstep (by omega) hjR i))
  have hne : Block new j ⊆ O j i := (block_mono_length (by omega)).trans hnsub
  have hnocross : wall ∉ Block new (r i+j) := fun hh ↦
    Set.disjoint_left.mp ((hval j hjR).separate i b hib) (hnsub hh) hw
  have hnew := block_either_side hnocross
  have hcap (a : ℕ) (ha : Block a j ⊆ O j i) : a+j ≤ C := by
    have hlast : a+j-1 ∈ Block a j := ⟨by omega, by omega⟩
    have hbounds := (hval j hjR).pool i _ (ha hlast)
    omega
  cases left
  · have hOldRight : wall < old := by simpa [fitsSide] using hoside
    have hNewLeft := hnew.resolve_right (by simpa [fitsSide] using hnside)
    exact ⟨i,b,wall,new,old,j,O j,hib,hw,hne,hol,by omega,hOldRight,hcap old hol,hjpos,hjR,hO j hjR⟩
  · have hOldLeft : old+r i+(j-1) ≤ wall := by simpa [fitsSide, Nat.add_assoc] using hoside
    have hNewRight := hnew.resolve_left (by simpa [fitsSide] using hnside)
    exact ⟨i,b,wall,old,new,j,O j,hib,hw,hol,hne,by have := hp i; omega,hNewRight,hcap new hne,hjpos,hjR,hO j hjR⟩

private def lower (r : Demands) (i : Client) (offset : ℕ) : Demands :=
  Function.update r i (r i - offset)

private theorem lower_bump (r : Demands) (i k : Client) {offset : ℕ} (ho : offset ≤ r i) :
    lower (bump r k) i offset = bump (lower r i offset) k := by
  funext q
  by_cases hqi : q = i
  · subst q
    by_cases hik : i = k
    · subst k
      simp [lower, bump]
      omega
    · simp [lower, bump, hik]
  · by_cases hqk : q = k
    · subst k
      simp [lower, bump, hqi]
    · simp [lower, bump, hqi, hqk]

private theorem lower_grow (r : Demands) (i : Client) (j : ℕ) : lower (grow r i j) i j = r := by
  funext k
  by_cases hk : k=i
  · subst k; simp [lower, grow]
  · simp [lower, grow, hk]

private def project (f : ℕ → ℕ) (D : Set ℕ) (S : Ownership) : Ownership :=
  fun i ↦ f '' (S i \ D)

private theorem project_mono (f : ℕ → ℕ) (D : Set ℕ) {S U : Ownership} (h : ∀ i, S i ⊆ U i) :
    ∀ i, project f D S i ⊆ project f D U i := by
  intro i
  apply Set.image_mono
  intro x hx
  exact ⟨h i hx.1, hx.2⟩

private theorem projected_block_bound {C a n : ℕ} (h : Block a n ⊆ Set.Iio C) (hn : 0 < n) : a+n≤C := by
  have hl : a+n-1 ∈ Block a n := ⟨by omega, by omega⟩
  have hb : a+n-1<C := h hl
  omega

/-- The two pieces of removed space already belong to client `i`.
The persistent cell `wall` prevents any of that client's witnesses from
meeting both pieces, so the required length may be lowered uniformly. -/
private theorem transfer_winning {C C' R offset wall : ℕ} {i b : Client} {D : Set ℕ} {f : ℕ→ℕ}
    (hib : i≠b)
    (hbound : ∀ x, x<C → x∉D → f x<C')
    (hinj : Set.InjOn f (Set.Iio C \ D))
    (hshrink : ∀ a n, a+n≤C → wall∉Block a n →
      ∃ a', Block a' (n-offset) ⊆ f '' (Block a n \ D))
    (hkeep : ∀ a n, a+n≤C → Disjoint (Block a n) D →
      ∃ a', Block a' n ⊆ f '' (Block a n \ D))
    {r : Demands} {S : Ownership} (hw : Winning C R r S)
    (hoff : offset ≤ r i) (hcuts : D ⊆ S i) (hwall : wall ∈ S b) :
    Winning C' R (lower r i offset) (project f D S) := by
  have valid_map (r : Demands) (S : Ownership) (hv : ValidGrid C r S)
      (hcuts : D ⊆ S i) (hwall : wall ∈ S b) :
      ValidGrid C' (lower r i offset) (project f D S) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro k y ⟨x, ⟨hxS,hxD⟩, rfl⟩
      exact hbound x (hv.pool k x hxS) hxD
    · intro k l hkl
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, ⟨hxS,hxD⟩,rfl⟩ ⟨y, ⟨hyS,hyD⟩,hy⟩
      have he := hinj (show x∈Set.Iio C \ D from ⟨hv.pool k x hxS,hxD⟩)
        (show y∈Set.Iio C \ D from ⟨hv.pool l y hyS,hyD⟩) hy.symm
      subst y
      exact Set.disjoint_left.mp (hv.separate k l hkl) hxS hyS
    · intro k
      by_cases h0 : lower r i offset k = 0
      · refine ⟨0,by omega,?_⟩
        rw [h0]
        intro x hx
        exact False.elim (Nat.not_lt_of_ge hx.1 hx.2)
      obtain ⟨a,hcap,ha⟩ := hv.witness k
      have sim (a' : ℕ) (ha' : Block a' (lower r i offset k) ⊆ f '' (Block a (r k) \ D)) :
          a'+lower r i offset k ≤ C' ∧ Block a' (lower r i offset k) ⊆ project f D S k := by
        constructor
        · apply projected_block_bound _ (Nat.pos_of_ne_zero h0)
          intro x hx
          obtain ⟨y,⟨hy,hyD⟩,rfl⟩ := ha' hx
          exact hbound y (hv.pool k y (ha hy)) hyD
        · exact ha'.trans (Set.image_mono (fun x hx ↦ ⟨ha hx.1,hx.2⟩))
      by_cases hki : k=i
      · subst k
        have hwall' : wall ∉ Block a (r i) := fun hx ↦
          Set.disjoint_left.mp (hv.separate i b hib) (ha hx) hwall
        obtain ⟨a',ha'⟩ := hshrink a (r i) hcap hwall'
        exact ⟨a', sim a' (by simpa [lower] using ha')⟩
      · have hds : Disjoint (Block a (r k)) D := Set.disjoint_left.mpr fun x hx hD ↦
          Set.disjoint_left.mp (hv.separate k i hki) (ha hx) (hcuts hD)
        obtain ⟨a',ha'⟩ := hkeep a (r k) hcap hds
        exact ⟨a', sim a' (by simpa [lower,hki] using ha')⟩
  induction R generalizing r S with
  | zero => exact valid_map r S hw.valid hcuts hwall
  | succ R ih =>
    refine ⟨valid_map r S hw.valid hcuts hwall, ?_⟩
    intro k
    obtain ⟨U,hSU,hU⟩ := hw.2 k
    have hoU : offset ≤ bump r k i := by
      by_cases hik : i=k
      · subst k; simp [bump]; omega
      · simpa [bump,hik] using hoff
    refine ⟨project f D U,project_mono f D hSU,?_⟩
    rw [← lower_bump r i k hoff]
    exact ih hU hoU (hcuts.trans (hSU i)) (hSU b hwall)

private theorem winning_capacity_of_geometry
    (geometry : ∀ C lo hi size wall : ℕ, 0 < size → lo+size ≤ wall → wall < hi → hi+size ≤ C →
      ∃ f : ℕ→ℕ,
        let D := Block lo size ∪ Block hi size
        (∀ x, x<C → x∉D → f x<C-2*size) ∧
        Set.InjOn f (Set.Iio C \ D) ∧
        (∀ a n, a+n≤C → wall∉Block a n → ∃ a', Block a' (n-size) ⊆ f '' (Block a n \ D)) ∧
        (∀ a n, a+n≤C → Disjoint (Block a n) D → ∃ a', Block a' n ⊆ f '' (Block a n \ D)))
    {C R : ℕ} {r : Demands} {S : Ownership} (hw : Winning C R r S) (hp : ∀ i, 0 < r i) :
    (∑ i, r i)+2*R ≤ C := by
  induction R using Nat.strong_induction_on generalizing C r S with
  | _ R ih =>
    by_contra! hc
    obtain ⟨i,b,wall,lo,hi,j,U,hib,hwall,hlo,hhi,hloW,hWhi,hhiC,hj,hjR,hU⟩ :=
      forced_split hw hp hc
    obtain ⟨f,hbound,hinj,hshrink,hkeep⟩ := geometry C lo hi j wall hj hloW hWhi hhiC
    have hD : Block lo j ∪ Block hi j ⊆ U i := Set.union_subset hlo hhi
    have hj' : j ≤ grow r i j i := by simp [grow]
    have hred := transfer_winning hib hbound hinj hshrink hkeep hU hj' hD hwall
    rw [lower_grow] at hred
    have himpossible := ih (R-j) (by omega) hred hp
    have hroom : 2*j ≤ C := by omega
    omega

/-- Three clients with positive initial requests require two extra cells for each
possible further unit of demand. Prior grants may have arbitrary shapes. -/
theorem winning_capacity {C R : ℕ} {r : Demands} {S : Ownership}
    (h : Winning C R r S) (hp : ∀ i, 0 < r i) : (∑ i, r i)+2*R ≤ C := by
  apply winning_capacity_of_geometry _ h hp
  intro C lo hi j wall hj hlo hhi hcap
  let D := Block lo j ∪ Block hi j
  have hab : lo+j ≤ hi := by omega
  have rem (T : Set ℕ) : T \ D = T ∩ Compression.Remaining lo hi j := by
    ext x
    change (x∈T ∧ ¬((lo ≤ x ∧ x < lo+j) ∨ (hi ≤ x ∧ x < hi+j))) ↔
      x∈T ∧ (x < lo ∨ lo+j ≤ x) ∧ (x < hi ∨ hi+j ≤ x)
    by_cases hx : x∈T <;> simp only [hx, true_and, false_and]
    all_goals omega
  refine ⟨Compression.contractTwo lo hi j, ?_, ?_, ?_, ?_⟩
  · intro x hx hd
    have hx' : x ∈ Compression.Block 0 C \ D := ⟨⟨Nat.zero_le _, by simpa using hx⟩, hd⟩
    rw [rem] at hx'
    have hy := Set.mem_image_of_mem (Compression.contractTwo lo hi j) hx'
    rw [Compression.contractTwo_capacity hab hcap] at hy
    simpa only [Nat.zero_add] using hy.2
  · intro x hx y hy hh
    exact Compression.contractTwo_injective_on hab
      (show x ∈ (Set.Iio C : Set ℕ) ∩ Compression.Remaining lo hi j from (rem _ ▸ hx)).2
      (show y ∈ (Set.Iio C : Set ℕ) ∩ Compression.Remaining lo hi j from (rem _ ▸ hy)).2 hh
  · intro s n _ hw
    refine ⟨Compression.contractTwo lo hi j s, ?_⟩
    change Block _ (n-j) ⊆ Compression.contractTwo lo hi j '' (Block s n \ D)
    rw [rem]
    change Compression.Block _ (n-j) ⊆ Compression.contractTwo lo hi j '' (Compression.Block s n ∩ _)
    rw [Compression.contractTwo_block_image hab]
    exact block_mono_length (Compression.contractTwo_length_wall hlo hhi hw)
  · intro s n _ hd
    refine ⟨Compression.contractTwo lo hi j s, ?_⟩
    change Block _ n ⊆ Compression.contractTwo lo hi j '' (Block s n \ D)
    rw [rem]
    change Compression.Block _ n ⊆ Compression.contractTwo lo hi j '' (Compression.Block s n ∩ _)
    rw [Compression.contractTwo_block_image hab, Compression.contractTwo_length_exact hj hab
      (hd.mono_right Set.subset_union_left) (hd.mono_right Set.subset_union_right)]

end ResourceHierarchy.Flat

open scoped BigOperators

namespace ResourceHierarchy

theorem two_le_of_sufficient {d : ℕ} {c : ℝ} (hd : 2 ≤ d) (hs : Sufficient d c) : 2 ≤ c := by
  apply two_le_from_flat_capacity hd hs
  intro C R S h
  simpa using Flat.winning_capacity h (fun _ => Nat.one_pos)

/-- The necessary and sufficient capacity in the complete binary tree of depth two. -/
theorem depth_two_exact (c : ℝ) : Sufficient 2 c ↔ 2 ≤ c :=
  ⟨two_le_of_sufficient le_rfl, sufficient_depth_two c⟩

theorem depth_two_minimum : IsLeast {c : ℝ | Sufficient 2 c} 2 :=
  ⟨(depth_two_exact 2).mpr le_rfl, fun c hc => (depth_two_exact c).mp hc⟩

end ResourceHierarchy

#print axioms ResourceHierarchy.Flat.winning_capacity
#print axioms ResourceHierarchy.two_le_of_sufficient
#print axioms ResourceHierarchy.depth_two_minimum
#print axioms ResourceHierarchy.depth_two_exact
