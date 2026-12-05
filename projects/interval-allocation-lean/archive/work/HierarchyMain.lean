import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
