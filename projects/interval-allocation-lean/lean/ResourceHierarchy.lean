import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Hierarchical space allocation

Online interval allocation for the complete binary tree, after N. K. Vereshchagin.
The proof uses Lean 4.19.0 and Mathlib v4.19.0.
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

theorem layer_mass (d : ℕ) (r : Path → ℝ) (h : RespectsTree d r) :
    ∀ n ≤ d, ∑ p ∈ Layer n, r p ≤ r [] := by
  induction d generalizing r with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    simp [this, Layer]
  | succ d ih =>
    intro n hn
    cases n with
    | zero => simp [Layer]
    | succ n =>
      have hchild (b : Bool) : RespectsTree d (fun p => r (b :: p)) := by
        intro p hp
        exact h (b :: p) (by simpa using hp)
      have hb (b : Bool) := ih (fun p => r (b :: p)) (hchild b) n (by omega)
      have hd : Disjoint ((Layer n).image (false :: ·)) ((Layer n).image (true :: ·)) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hq
        cases hv
      rw [Layer, Finset.sum_union hd, Finset.sum_image, Finset.sum_image]
      · exact (add_le_add (hb false) (hb true)).trans (h [] (by simp))
      all_goals intro a _ b _ hab; simpa using hab

theorem total_mass (d : ℕ) (r : Path → ℝ) (h : RespectsTree d r) (hr : r [] = 1) :
    ∑ p ∈ Nodes d, r p ≤ (d : ℝ) := by
  classical
  have hd : (↑(Finset.range d) : Set ℕ).PairwiseDisjoint (fun n => Layer (n + 1)) := by
    intro i _ j _ hij
    change Disjoint (Layer (i + 1)) (Layer (j + 1))
    rw [Finset.disjoint_left]
    intro p hi hj
    have hi' := (mem_layer p _).mp hi
    have hj' := (mem_layer p _).mp hj
    exact hij (by omega)
  rw [Nodes, Finset.sum_biUnion hd]
  calc
    ∑ n ∈ range d, ∑ p ∈ Layer (n + 1), r p ≤ ∑ _n ∈ range d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← hr]
      exact layer_mass d r h (n + 1) (by simpa using (Finset.mem_range.mp hn))
    _ = (d : ℝ) := by simp

/-- The size of the latest block before a given round. -/
noncomputable def quota (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => if quota r t < r t then 2 * r t else quota r t

noncomputable def added (r : ℕ → ℝ) (t : ℕ) : ℝ :=
  if quota r t < r t then 2 * r t else 0

noncomputable def spent (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => spent r t + added r t

theorem added_nonneg {r : ℕ → ℝ} (hr : ∀ t, 0 ≤ r t) (t : ℕ) : 0 ≤ added r t := by
  unfold added
  split
  · linarith [hr t]
  · rfl

theorem quota_covers (r : ℕ → ℝ) (hr : ∀ t, 0 ≤ r t) (t : ℕ) : r t ≤ quota r (t + 1) := by
  rw [quota]
  split <;> linarith [hr t]

theorem quota_bound (r : ℕ → ℝ) (hr : ∀ t, 0 ≤ r t) (hm : Monotone r) :
    ∀ t, quota r t ≤ 2 * r t := by
  intro t
  induction t with
  | zero => simp [quota, hr]
  | succ t ih =>
    rw [quota]
    have h := hm (Nat.le_succ t)
    split <;> linarith

theorem spent_bound (r : ℕ → ℝ) : ∀ t, spent r t ≤ 2 * quota r t := by
  intro t
  induction t with
  | zero => simp [spent, quota]
  | succ t ih =>
    rw [spent, quota, added]
    by_cases h : quota r t < r t <;> simp [h] <;> linarith

theorem quota_has_block (r : ℕ → ℝ) : ∀ t, quota r t = 0 ∨ ∃ s < t, quota r t = added r s := by
  intro t
  induction t with
  | zero => simp [quota]
  | succ t ih =>
    rw [quota]
    split
    · rename_i h
      exact Or.inr ⟨t, Nat.lt_succ_self t, by simp [added, h]⟩
    · rcases ih with h | ⟨s, hs, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, hs.trans (Nat.lt_succ_self t), h⟩

theorem quota_eq_of_history {r r' : ℕ → ℝ} :
    ∀ t, (∀ s < t, r s = r' s) → quota r t = quota r' t := by
  intro t
  induction t with
  | zero => simp [quota]
  | succ t ih =>
    intro h
    rw [quota, quota, ih (fun s hs => h s (by omega)), h t (by omega)]

theorem added_eq_of_history {r r' : ℕ → ℝ} (t : ℕ) (h : ∀ s ≤ t, r s = r' s) :
    added r t = added r' t := by
  simp only [added, quota_eq_of_history t (fun s hs => h s hs.le), h t le_rfl]

theorem spent_eq_of_history {r r' : ℕ → ℝ} :
    ∀ t, (∀ s < t, r s = r' s) → spent r t = spent r' t := by
  intro t
  induction t with
  | zero => simp [spent]
  | succ t ih =>
    intro h
    rw [spent, spent, ih (fun s hs => h s (by omega)), added_eq_of_history t (fun s hs => h s (by omega))]

noncomputable def used (d : ℕ) (r : ℕ → Path → ℝ) (t : ℕ) : ℝ :=
  ∑ p ∈ Nodes d, spent (fun s => r s p) t

noncomputable def start (d : ℕ) (r : ℕ → Path → ℝ) (t : ℕ) (p : Path) : ℝ :=
  used d r t + ∑ q ∈ (Nodes d).filter (· < p), added (fun s => r s q) t

noncomputable def finish (d : ℕ) (r : ℕ → Path → ℝ) (t : ℕ) (p : Path) : ℝ :=
  start d r t p + added (fun s => r s p) t

theorem used_succ (d : ℕ) (r : ℕ → Path → ℝ) (t : ℕ) :
    used d r (t + 1) = used d r t + ∑ p ∈ Nodes d, added (fun s => r s p) t := by
  simp only [used, spent, Finset.sum_add_distrib]

theorem used_monotone {d : ℕ} {r : ℕ → Path → ℝ} (h : ∀ t, Nonnegative (r t)) :
    Monotone (used d r) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [used_succ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => added_nonneg (fun t => h t p) t)

theorem used_nonneg {d : ℕ} {r : ℕ → Path → ℝ} (h : ∀ t, Nonnegative (r t)) (t : ℕ) :
    0 ≤ used d r t := by
  have hm := used_monotone (d := d) h (Nat.zero_le t)
  simpa [used, spent] using hm

theorem used_bound {d : ℕ} {r : ℕ → Path → ℝ} (h : Legal d r) (t : ℕ) :
    used d r (t + 1) ≤ 4 * (d : ℝ) := by
  calc
    used d r (t + 1) ≤ ∑ p ∈ Nodes d, 4 * r t p := by
      apply Finset.sum_le_sum
      intro p _
      have hs := spent_bound (fun s => r s p) (t + 1)
      have hq := quota_bound (fun s => r s p) (fun s => h.nonnegative s p) (h.growth p) t
      rw [quota] at hs
      split at hs <;> linarith
    _ = 4 * ∑ p ∈ Nodes d, r t p := (Finset.mul_sum ..).symm
    _ ≤ 4 * (d : ℝ) := by linarith [total_mass d (r t) (h.tree t) (h.root t)]

theorem used_le_start {d : ℕ} {r : ℕ → Path → ℝ} (h : ∀ t, Nonnegative (r t)) (t : ℕ) (p : Path) :
    used d r t ≤ start d r t p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => added_nonneg (fun s => h s q) t)

theorem finish_le {d : ℕ} {r : ℕ → Path → ℝ} (h : ∀ t, Nonnegative (r t))
    (t : ℕ) {p : Path} {s : Finset Path}
    (hsub : (Nodes d).filter (· < p) ⊆ s) (hmem : p ∈ s) :
    finish d r t p ≤ used d r t + ∑ q ∈ s, added (fun u => r u q) t := by
  classical
  have hi : insert p ((Nodes d).filter (· < p)) ⊆ s := Finset.insert_subset hmem hsub
  have hn : p ∉ (Nodes d).filter (· < p) := by simp
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hi (fun q _ _ => added_nonneg (fun u => h u q) t)
  rw [Finset.sum_insert hn] at hs
  unfold finish start
  linarith

theorem finish_le_used {d : ℕ} {r : ℕ → Path → ℝ} (h : ∀ t, Nonnegative (r t)) (t : ℕ)
    {p : Path} (hp : p ∈ Nodes d) : finish d r t p ≤ used d r (t + 1) := by
  rw [used_succ]
  exact finish_le h t (Finset.filter_subset ..) hp

theorem finish_le_later {d : ℕ} {r : ℕ → Path → ℝ} (h : ∀ t, Nonnegative (r t))
    {u v : ℕ} {p q : Path} (hp : p ∈ Nodes d) (huv : u < v ∨ u = v ∧ p < q) :
    finish d r u p ≤ start d r v q := by
  rcases huv with huv | ⟨rfl, hpq⟩
  · exact (finish_le_used h u hp).trans ((used_monotone h (by omega)).trans (used_le_start h v q))
  · exact finish_le h u
      (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hpq⟩)
      (Finset.mem_filter.mpr ⟨hp, hpq⟩)

noncomputable def allocate (d : ℕ) (c : ℝ) (r : ℕ → Path → ℝ) (t : ℕ) (p : Path) : Set ℝ :=
  if p = [] then Ioo 0 c else
    {x | ∃ s ≤ t, ∃ q ∈ Nodes d, Below p q ∧ x ∈ Ioo (start d r s q) (finish d r s q)}

theorem allocate_online (d : ℕ) (c : ℝ) : Online (allocate d c) := by
  intro r r' t h p
  have hstart (s : ℕ) (hs : s ≤ t) (q : Path) : start d r s q = start d r' s q := by
    unfold start used
    congr 1
    · apply Finset.sum_congr rfl
      intro w _
      exact spent_eq_of_history s (fun u hu => congrFun (h u (hu.le.trans hs)) w)
    · apply Finset.sum_congr rfl
      intro w _
      exact added_eq_of_history s (fun u hu => congrFun (h u (hu.trans hs)) w)
  have hf (s : ℕ) (hs : s ≤ t) (q : Path) : finish d r s q = finish d r' s q := by
    rw [finish, finish, hstart s hs q, added_eq_of_history s (fun u hu => congrFun (h u (hu.trans hs)) q)]
  unfold allocate
  split
  · rfl
  · ext x
    constructor <;> rintro ⟨s, hs, q, hq, hb, hx⟩
    · exact ⟨s, hs, q, hq, hb, by rwa [← hstart s hs q, ← hf s hs q]⟩
    · exact ⟨s, hs, q, hq, hb, by rwa [hstart s hs q, hf s hs q]⟩

theorem sufficient_linear (d : ℕ) (c : ℝ) (hc : max 1 (4 * (d : ℝ)) ≤ c) : Sufficient d c := by
  classical
  have hone : 1 ≤ c := (le_max_left _ _).trans hc
  have hfour : 4 * (d : ℝ) ≤ c := (le_max_right _ _).trans hc
  refine ⟨allocate d c, allocate_online d c, ?_⟩
  intro r hr
  have hpool (t : ℕ) (p : Path) : allocate d c r t p ⊆ Ioo 0 c := by
    intro x hx
    unfold allocate at hx
    split at hx
    · exact hx
    · obtain ⟨s, _, q, hq, _, hx⟩ := hx
      exact ⟨(used_nonneg hr.nonnegative s).trans_lt ((used_le_start hr.nonnegative s q).trans_lt hx.1),
        hx.2.trans_le ((finish_le_used hr.nonnegative s hq).trans ((used_bound hr s).trans hfour))⟩
  refine ⟨fun t => by simp [allocate], fun t p _ => hpool t p, ?_, ?_, ?_, ?_⟩
  · intro t p q _ hb x hx
    by_cases hp : p = []
    · simpa [allocate, hp] using hpool t q hx
    · have hq : q ≠ [] := by
        obtain ⟨tail, he⟩ := hb
        intro hqn
        apply hp
        simp [hqn] at he
        exact he.1
      simp only [allocate, if_neg hp, if_neg hq, Set.mem_setOf_eq] at hx ⊢
      obtain ⟨s, hs, q', hq', hqq', hx⟩ := hx
      exact ⟨s, hs, q', hq', below_trans hb hqq', hx⟩
  · intro t p _
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [allocate, List.append_eq_nil_iff, List.cons_ne_nil, and_false, if_false,
      Set.mem_setOf_eq] at hx hy
    obtain ⟨s, _, a, ha, hpa, hx⟩ := hx
    obtain ⟨u, _, b, hb, hpb, hy⟩ := hy
    rcases lt_trichotomy s u with hsu | rfl | hus
    · exact (not_lt_of_ge (finish_le_later hr.nonnegative ha (Or.inl hsu))) (hy.1.trans hx.2)
    · rcases lt_trichotomy a b with hab | rfl | hba
      · exact (not_lt_of_ge (finish_le_later hr.nonnegative ha (Or.inr ⟨rfl, hab⟩))) (hy.1.trans hx.2)
      · exact siblings_no_common_descendant p a hpa hpb
      · exact (not_lt_of_ge (finish_le_later hr.nonnegative hb (Or.inr ⟨rfl, hba⟩))) (hx.1.trans hy.2)
    · exact (not_lt_of_ge (finish_le_later hr.nonnegative hb (Or.inl hus))) (hx.1.trans hy.2)
  · intro t p _ x hx
    simp only [allocate] at hx ⊢
    split at hx <;> rename_i hp <;> simp only [hp, if_true, if_false, Set.mem_setOf_eq] at hx ⊢
    · exact hx
    · obtain ⟨s, hs, q, hq, hb, hx⟩ := hx
      exact ⟨s, hs.trans (Nat.le_succ _), q, hq, hb, hx⟩
  · intro t p hpd
    by_cases hp : p = []
    · subst p
      refine ⟨0, ?_⟩
      simpa [allocate, hr.root t] using (Set.Ioo_subset_Ioo le_rfl hone)
    · by_cases hz : r t p = 0
      · exact ⟨0, by simp [hz]⟩
      · have hcover := quota_covers (fun s => r s p) (fun s => hr.nonnegative s p) t
        rcases quota_has_block (fun s => r s p) (t + 1) with he | ⟨s, hs, he⟩
        · exact False.elim (hz (le_antisymm (he ▸ hcover) (hr.nonnegative t p)))
        · refine ⟨start d r s p, ?_⟩
          intro x hx
          simp only [allocate, if_neg hp, Set.mem_setOf_eq]
          refine ⟨s, by omega, p, (mem_nodes p d).mpr ⟨hp, hpd⟩, below_refl p, hx.1, ?_⟩
          exact hx.2.trans_le (add_le_add_left (he ▸ hcover) _)

theorem one_le_of_sufficient {d : ℕ} {c : ℝ} (h : Sufficient d c) : 1 ≤ c := by
  obtain ⟨A, _, hA⟩ := h
  let r : ℕ → Path → ℝ := fun _ p => if p = [] then 1 else 0
  have hr : Legal d r := by
    refine ⟨fun _ => by simp [r], ?_, ?_, fun _ _ _ _ => le_rfl, ?_⟩
    · intro t p
      by_cases hp : p = [] <;> simp [r, hp]
    · intro t p _
      by_cases hp : p = [] <;> simp [r, hp]
    · intro t p
      by_cases hp : p = []
      · exact ⟨1, by simp [r, hp]⟩
      · exact ⟨0, by simp [r, hp]⟩
  have hv := hA r hr
  obtain ⟨a, ha⟩ := hv.witness 0 [] (Nat.zero_le d)
  rw [hr.root 0, hv.root 0] at ha
  obtain ⟨hl, hu⟩ := (Set.Ioo_subset_Ioo_iff (by linarith : a < a + 1)).mp ha
  linarith

private def shallow (c : ℝ) (r : ℕ → Path → ℝ) (t : ℕ) : Path → Set ℝ
  | [] => Ioo 0 c
  | false :: _ => Ioo 0 (r t [false])
  | true :: _ => Ioo (c - r t [true]) c

theorem sufficient_shallow (d : ℕ) (hd : d ≤ 1) (c : ℝ) (hc : 1 ≤ c) : Sufficient d c := by
  refine ⟨shallow c, ?_, ?_⟩
  · intro r r' t h p
    cases p with
    | nil => rfl
    | cons b q => cases b <;> simp [shallow, h t le_rfl]
  intro r hr
  have hsum (t : ℕ) (hdp : 0 < d) : r t [false] + r t [true] ≤ 1 := by
    simpa [hr.root t] using hr.tree t [] hdp
  have hpool (t : ℕ) (p : Path) (hp : p.length ≤ d) : shallow c r t p ⊆ Ioo 0 c := by
    cases p with
    | nil => exact Set.Subset.rfl
    | cons b q =>
      have hs := hsum t (by simp at hp; omega)
      cases b
      · exact Ioo_subset_Ioo le_rfl (by linarith [hr.nonnegative t [true]])
      · exact Ioo_subset_Ioo (by linarith [hr.nonnegative t [false]]) le_rfl
  refine ⟨fun _ => rfl, hpool, ?_, ?_, ?_, ?_⟩
  · intro t p q hq hb
    obtain ⟨tail, rfl⟩ := hb
    cases p with
    | nil => simpa [shallow] using hpool t tail (by simpa using hq)
    | cons b p =>
      have ht : tail.length = 0 := by simp at hq; omega
      have ht' : tail = [] := List.length_eq_zero_iff.mp ht
      simp [ht']
  · intro t p hp
    have hp0 : p.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hp0
    have hs := hsum t hp
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x ∈ Ioo 0 (r t [false]) at hx
    change x ∈ Ioo (c - r t [true]) c at hy
    linarith [hx.2, hy.1]
  · intro t p _
    cases p with
    | nil => exact Set.Subset.rfl
    | cons b p =>
      cases b
      · exact Ioo_subset_Ioo le_rfl (hr.growth [false] (Nat.le_succ t))
      · exact Ioo_subset_Ioo (by linarith [hr.growth [true] (Nat.le_succ t)]) le_rfl
  · intro t p hp
    cases p with
    | nil => exact ⟨0, by simpa [shallow, hr.root t] using (Ioo_subset_Ioo le_rfl hc)⟩
    | cons b p =>
      have hp0 : p.length = 0 := by simp at hp; omega
      obtain rfl := List.length_eq_zero_iff.mp hp0
      cases b
      · exact ⟨0, by simp [shallow]⟩
      · exact ⟨c - r t [true], by simp [shallow]⟩

theorem shallow_optimum {d : ℕ} (hd : d ≤ 1) (c : ℝ) : Sufficient d c ↔ 1 ≤ c :=
  ⟨one_le_of_sufficient, sufficient_shallow d hd c⟩

end ResourceHierarchy

open Set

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

end ResourceHierarchy

namespace ResourceHierarchy

private def truncateTrace (d : ℕ) (r : ℕ → Path → ℝ) (t : ℕ) (p : Path) : ℝ :=
  if p.length ≤ d then r t p else 0

private theorem legal_truncateTrace {d e : ℕ} {r : ℕ → Path → ℝ}
    (hr : Legal d r) : Legal e (truncateTrace d r) := by
  have nonneg (t : ℕ) (p : Path) : 0 ≤ truncateTrace d r t p := by
    by_cases h : p.length ≤ d
    · simpa [truncateTrace, h] using hr.nonnegative t p
    · simp [truncateTrace, h]
  refine ⟨fun t => by simp [truncateTrace, hr.root t], nonneg, ?_, ?_, ?_⟩
  · intro t p _
    by_cases h : p.length < d
    · have h' : p.length + 1 ≤ d := by omega
      simpa [truncateTrace, h.le, h'] using hr.tree t p h
    · have h' : ¬ p.length + 1 ≤ d := by omega
      simpa [truncateTrace, h'] using nonneg t p
  · intro p s t hst
    by_cases h : p.length ≤ d <;> simp [truncateTrace, h, hr.growth p hst]
  · intro t p
    by_cases h : p.length ≤ d
    · simpa [truncateTrace, h] using hr.rational t p
    · exact ⟨0, by simp [truncateTrace, h]⟩

/-- Any strategy for the deeper complete binary tree also works on its truncation. -/
theorem sufficient_of_le_depth {d e : ℕ} {c : ℝ}
    (hde : d ≤ e) (he : Sufficient e c) : Sufficient d c := by
  obtain ⟨A, hA, hvalid⟩ := he
  refine ⟨fun r => A (truncateTrace d r), ?_, ?_⟩
  · intro r r' t h p
    apply hA _ _ t _ p
    intro s hs
    funext q
    simp [truncateTrace, h s hs]
  · intro r hr
    have h := hvalid _ (legal_truncateTrace hr)
    refine ⟨h.root, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t p hp => h.pool t p (hp.trans hde)
    · exact fun t p q hq hb => h.nested t p q (hq.trans hde) hb
    · exact fun t p hp => h.siblings t p (hp.trans_le hde)
    · exact fun t p hp => h.grows t p (hp.trans hde)
    · intro t p hp
      simpa [truncateTrace, hp] using h.witness t p (hp.trans hde)

end ResourceHierarchy

open Set

namespace ResourceHierarchy

/-- Normalized grid demands are integer multiples of `1/K`. -/
def OnGrid (K : ℕ) (r : ℕ → Path → ℝ) : Prop :=
  ∀ t p, ∃ z : ℤ, r t p = (z : ℝ) / K

def GridSufficient (d K : ℕ) (c : ℝ) : Prop :=
  ∃ A, Online A ∧ ∀ r, Legal d r → OnGrid K r → ValidAllocation d c r (A r)

theorem restrict_to_grid {d K : ℕ} {c : ℝ} (h : Sufficient d c) : GridSufficient d K c := by
  obtain ⟨A, ho, hv⟩ := h
  exact ⟨A, ho, fun r hr _ => hv r hr⟩

/-- Round from the leaves upward, increasing parents where needed. -/
noncomputable def roundAt (scale : ℝ) (r : Path → ℝ) : ℕ → Path → ℤ
  | 0, p => ⌈scale * r p⌉
  | h + 1, p => max ⌈scale * r p⌉
      (roundAt scale r h (p ++ [false]) + roundAt scale r h (p ++ [true]))

theorem roundAt_lower (scale : ℝ) (r : Path → ℝ) (h : ℕ) (p : Path) :
    scale * r p ≤ (roundAt scale r h p : ℝ) := by
  cases h with
  | zero => exact Int.le_ceil _
  | succ h =>
    apply (Int.le_ceil _).trans
    exact Int.cast_le.mpr (le_max_left _ _)

theorem roundAt_mono {scale : ℝ} (hs : 0 ≤ scale) {r r' : Path → ℝ}
    (hr : ∀ p, r p ≤ r' p) (h : ℕ) (p : Path) : roundAt scale r h p ≤ roundAt scale r' h p := by
  induction h generalizing p with
  | zero => exact Int.ceil_mono (mul_le_mul_of_nonneg_left (hr p) hs)
  | succ h ih =>
    rw [roundAt, roundAt]
    exact max_le_max (Int.ceil_mono (mul_le_mul_of_nonneg_left (hr p) hs))
      (add_le_add (ih _) (ih _))

theorem roundAt_upper {scale : ℝ} (hs : 0 ≤ scale) {d : ℕ} {r : Path → ℝ}
    (hr : RespectsTree d r) (h : ℕ) (p : Path) (hp : p.length + h ≤ d) :
    (roundAt scale r h p : ℝ) ≤ scale * r p + 2 ^ h := by
  induction h generalizing p with
  | zero => simpa [roundAt] using (Int.ceil_lt_add_one (scale * r p)).le
  | succ h ih =>
    have hl := ih (p ++ [false]) (by simp; omega)
    have hu := ih (p ++ [true]) (by simp; omega)
    have ht := mul_le_mul_of_nonneg_left (hr p (by omega)) hs
    have hpow : 1 ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [roundAt, Int.cast_max, Int.cast_add, pow_succ]
    apply max_le
    · linarith [Int.ceil_lt_add_one (scale * r p)]
    · rw [mul_add] at ht
      linarith

noncomputable def gridVector (d K : ℕ) (r : Path → ℝ) (p : Path) : ℝ :=
  if p = [] then 1 else
    (roundAt ((K : ℝ) - (2 : ℝ) ^ d) r (d - p.length) p : ℝ) / K

theorem gridVector_majorizes {d K : ℕ} (hK : (2 : ℝ) ^ d < K) {r : Path → ℝ}
    (hr : r [] = 1) (p : Path) :
    (((K : ℝ) - (2 : ℝ) ^ d) / K) * r p ≤ gridVector d K r p := by
  have hpow : 0 < (2 : ℝ) ^ d := pow_pos (by norm_num) _
  have hk : 0 < (K : ℝ) := hpow.trans hK
  by_cases hp : p = []
  · subst p
    simpa [gridVector, hr] using (div_le_one_of_le₀ (by linarith : (K : ℝ) - 2 ^ d ≤ K) hk.le)
  · rw [gridVector, if_neg hp, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (roundAt_lower ..) hk.le

theorem gridVector_tree {d K : ℕ} (hK : (2 : ℝ) ^ d < K) {r : Path → ℝ}
    (hr : RespectsTree d r) (hr0 : r [] = 1) : RespectsTree d (gridVector d K r) := by
  intro p hp
  have hpow : 0 < (2 : ℝ) ^ d := pow_pos (by norm_num) _
  have hk : 0 < (K : ℝ) := hpow.trans hK
  let scale := (K : ℝ) - (2 : ℝ) ^ d
  have hs : 0 ≤ scale := sub_nonneg.mpr hK.le
  have hn (b : Bool) : p ++ [b] ≠ [] := by simp
  have hlen (b : Bool) : (p ++ [b]).length = p.length + 1 := by simp
  rw [gridVector, if_neg (hn false), gridVector, if_neg (hn true), ← add_div]
  change ((roundAt scale r (d - (p ++ [false]).length) (p ++ [false]) : ℝ) +
    (roundAt scale r (d - (p ++ [true]).length) (p ++ [true]) : ℝ)) / K ≤ gridVector d K r p
  rw [hlen, hlen]
  by_cases hp0 : p = []
  · subst p
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using (Nat.ne_of_gt hp))
    simp only [List.length_nil, zero_add, Nat.add_sub_cancel, gridVector, if_true]
    apply (div_le_iff₀ hk).2
    have hl := roundAt_upper hs hr n [false] (by simp; omega)
    have hu := roundAt_upper hs hr n [true] (by simp; omega)
    have ht := mul_le_mul_of_nonneg_left (hr [] hp) hs
    rw [hr0, mul_one, mul_add] at ht
    simp only [List.nil_append] at ht ⊢
    dsimp [scale] at ht hl hu ⊢
    simp only [pow_succ] at ht hl hu ⊢
    linarith
  · rw [gridVector, if_neg hp0]
    have he : d - p.length = (d - (p.length + 1)) + 1 := by omega
    rw [he]
    apply div_le_div_of_nonneg_right _ hk.le
    rw [roundAt, Int.cast_max, Int.cast_add]
    exact le_max_right _ _

theorem grid_history {d K : ℕ} (hK : (2 : ℝ) ^ d < K) {r : ℕ → Path → ℝ} (hr : Legal d r) :
    Legal d (fun t => gridVector d K (r t)) ∧ OnGrid K (fun t => gridVector d K (r t)) := by
  have hKpos : 0 < (K : ℝ) := (pow_pos (show (0 : ℝ) < 2 by norm_num) d).trans hK
  have hs : 0 ≤ (K : ℝ) - 2 ^ d := sub_nonneg.mpr hK.le
  have hon : OnGrid K (fun t => gridVector d K (r t)) := by
    intro t p
    by_cases hp : p = []
    · exact ⟨K, by simp [gridVector, hp, ne_of_gt hKpos]⟩
    · exact ⟨roundAt ((K : ℝ) - (2 : ℝ) ^ d) (r t) (d - p.length) p, by simp [gridVector, hp]⟩
  refine ⟨⟨fun _ => by simp [gridVector], ?_, fun t => gridVector_tree hK (hr.tree t) (hr.root t), ?_, ?_⟩, hon⟩
  · intro t p
    exact (mul_nonneg (div_nonneg hs hKpos.le) (hr.nonnegative t p)).trans
      (gridVector_majorizes hK (hr.root t) p)
  · intro p a b hab
    by_cases hp : p = []
    · simp [gridVector, hp]
    · simp only [gridVector, if_neg hp]
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr
        (roundAt_mono hs (fun q => hr.growth q hab) _ p)) hKpos.le
  · intro t p
    obtain ⟨z, hz⟩ := hon t p
    exact ⟨(z : ℚ) / K, by simpa using hz⟩

theorem lift_grid_strategy {d K : ℕ} {c : ℝ} (hK : (2 : ℝ) ^ d < K)
    (h : GridSufficient d K c) :
    Sufficient d (c / (((K : ℝ) - (2 : ℝ) ^ d) / K)) := by
  obtain ⟨A, ho, hv⟩ := h
  let ratio : ℝ := ((K : ℝ) - (2 : ℝ) ^ d) / K
  have hm : 0 < ratio := div_pos (sub_pos.mpr hK) ((pow_pos (by norm_num) _).trans hK)
  let B : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ :=
    fun r t p => {x | x * ratio ∈ A (fun u => gridVector d K (r u)) t p}
  refine ⟨B, ?_, ?_⟩
  · intro r r' t hsame p
    unfold B
    rw [ho _ _ t (fun s hs => congrArg (gridVector d K) (hsame s hs)) p]
  · intro r hr
    let q := fun u => gridVector d K (r u)
    obtain ⟨hq, hgrid⟩ := grid_history hK hr
    have hA := hv q hq hgrid
    have hscale (x : ℝ) : x * ratio ∈ Ioo 0 c ↔ x ∈ Ioo 0 (c / ratio) := by
      change (0 < x * ratio ∧ x * ratio < c) ↔ (0 < x ∧ x < c / ratio)
      rw [lt_div_iff₀ hm]
      constructor
      · intro h; exact ⟨pos_of_mul_pos_left h.1 hm.le, h.2⟩
      · intro h; exact ⟨mul_pos h.1 hm, h.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      ext x
      change x * ratio ∈ A q t [] ↔ x ∈ Ioo 0 (c / ratio)
      rw [hA.root t]
      exact hscale x
    · intro t p hp x hx
      exact (hscale x).mp (hA.pool t p hp hx)
    · intro t p p' hp' hb x hx
      exact hA.nested t p p' hp' hb hx
    · intro t p hp
      exact Set.disjoint_left.mpr (fun x hx hy => (Set.disjoint_left.mp (hA.siblings t p hp)) hx hy)
    · intro t p hp x hx
      exact hA.grows t p hp hx
    · intro t p hp
      obtain ⟨a, ha⟩ := hA.witness t p hp
      refine ⟨a / ratio, ?_⟩
      intro x hx
      apply ha
      have hleft := hx.1
      have hright := mul_lt_mul_of_pos_right hx.2 hm
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hm)] at hright
      refine ⟨(div_lt_iff₀ hm).mp hleft, hright.trans_le ?_⟩
      have hsize := gridVector_majorizes hK (hr.root t) p
      exact add_le_add_left (by simpa only [mul_comm] using hsize) _

noncomputable def capacityInfimum (d : ℕ) : ℝ := sInf {c | Sufficient d c}

noncomputable def gridInfimum (d K : ℕ) : ℝ := sInf {c | GridSufficient d K c}

/-- Restriction and rounding give lower and upper estimates from the same grid. -/
theorem grid_infimum_bounds {d K : ℕ} (hK : (2 : ℝ) ^ d < K) :
    gridInfimum d K ≤ capacityInfimum d ∧
      capacityInfimum d ≤ gridInfimum d K / (((K : ℝ) - (2 : ℝ) ^ d) / K) := by
  let ratio : ℝ := ((K : ℝ) - (2 : ℝ) ^ d) / K
  have hm : 0 < ratio := div_pos (sub_pos.mpr hK) ((pow_pos (by norm_num) _).trans hK)
  let B : Set ℝ := {c | Sufficient d c}
  let G : Set ℝ := {c | GridSufficient d K c}
  have hb : B.Nonempty := ⟨_, sufficient_linear d _ le_rfl⟩
  have hg : G.Nonempty := ⟨_, restrict_to_grid (sufficient_linear d _ le_rfl)⟩
  have hbdd : BddBelow B := ⟨1, fun _ hc => one_le_of_sufficient hc⟩
  have hgdd : BddBelow G := by
    refine ⟨ratio, ?_⟩
    intro a ha
    have h := one_le_of_sufficient (lift_grid_strategy hK ha)
    simpa using (le_div_iff₀ hm).mp h
  change sInf G ≤ sInf B ∧ sInf B ≤ sInf G / ratio
  constructor
  · exact le_csInf hb (fun _ hc => csInf_le hgdd (restrict_to_grid hc))
  · rw [le_div_iff₀ hm]
    apply le_csInf hg
    intro a ha
    exact (le_div_iff₀ hm).mp (csInf_le hbdd (lift_grid_strategy hK ha))

end ResourceHierarchy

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

open Set

namespace ResourceHierarchy

theorem capacity_infimum_shallow {d : ℕ} (hd : d ≤ 1) : capacityInfimum d = 1 := by
  have hb : BddBelow {c : ℝ | Sufficient d c} := ⟨1, fun _ hc => one_le_of_sufficient hc⟩
  have hn : ({c : ℝ | Sufficient d c} : Set ℝ).Nonempty :=
    ⟨1, sufficient_shallow d hd 1 le_rfl⟩
  exact le_antisymm (csInf_le hb (sufficient_shallow d hd 1 le_rfl))
    (le_csInf hn (fun _ hc => one_le_of_sufficient hc))

theorem capacity_infimum_linear (d : ℕ) : capacityInfimum d ≤ max 1 (4 * (d : ℝ)) := by
  have hb : BddBelow {c : ℝ | Sufficient d c} := ⟨1, fun _ hc => one_le_of_sufficient hc⟩
  exact csInf_le hb (sufficient_linear d _ le_rfl)

theorem capacity_infimum_three_halves {d : ℕ} (hd : 2 ≤ d) : (3 : ℝ) / 2 ≤ capacityInfimum d := by
  have hn : ({c : ℝ | Sufficient d c} : Set ℝ).Nonempty :=
    ⟨_, sufficient_linear d _ le_rfl⟩
  exact le_csInf hn (fun _ hc => three_halves_le_of_sufficient hd hc)

theorem capacity_infimum_two_bounds : (3 : ℝ) / 2 ≤ capacityInfimum 2 ∧ capacityInfimum 2 ≤ 2 := by
  have hb : BddBelow {c : ℝ | Sufficient 2 c} := ⟨1, fun _ hc => one_le_of_sufficient hc⟩
  exact ⟨capacity_infimum_three_halves le_rfl, csInf_le hb (sufficient_depth_two 2 le_rfl)⟩

end ResourceHierarchy
