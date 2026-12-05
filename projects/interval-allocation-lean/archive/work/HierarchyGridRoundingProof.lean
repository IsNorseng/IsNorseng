import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rounding monotone demands on finite binary trees

For scale S and L leaves, the bottom-up integer ceiling rule produces a feasible
request tree with root budget S+L-1. Unary vertices and arbitrary excess of a
parent's request over the sum of its children are allowed.
-/

namespace ResourceHierarchy.GridRounding

inductive Tree (α : Type) where
  | leaf (request : α)
  | one (request : α) (child : Tree α)
  | fork (request : α) (left right : Tree α)

namespace Tree

def root : Tree α → α
  | .leaf x | .one x _ | .fork x _ _ => x

def leaves : Tree α → ℕ
  | .leaf _ => 1
  | .one _ t => t.leaves
  | .fork _ l r => l.leaves + r.leaves

theorem leaves_pos (t : Tree α) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | one _ _ ih => exact ih
  | fork _ _ _ il ir => exact add_pos il ir

def Feasible [Zero α] [LE α] [Add α] : Tree α → Prop
  | .leaf x => 0 ≤ x
  | .one x t => 0 ≤ x ∧ t.root ≤ x ∧ t.Feasible
  | .fork x l r => 0 ≤ x ∧ l.root + r.root ≤ x ∧ l.Feasible ∧ r.Feasible

/-- A pointwise relation on two labellings of the same finite tree. -/
inductive Rel (P : α → β → Prop) : Tree α → Tree β → Prop where
  | leaf {x y} : P x y → Rel P (.leaf x) (.leaf y)
  | one {x y a b} : P x y → Rel P a b → Rel P (.one x a) (.one y b)
  | fork {x y a b c d} : P x y → Rel P a c → Rel P b d →
      Rel P (.fork x a b) (.fork y c d)

theorem Rel.atRoot {P : α → β → Prop} {t u} (h : Rel P t u) : P t.root u.root := by
  cases h <;> assumption

theorem Rel.leaves_eq {P : α → β → Prop} {t u} (h : Rel P t u) : t.leaves = u.leaves := by
  induction h with
  | leaf => rfl
  | one _ _ ih => exact ih
  | fork _ _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

noncomputable def rounded (S : ℕ) : Tree ℝ → Tree ℕ
  | .leaf x => .leaf ⌈(S : ℝ) * x⌉₊
  | .one x a =>
      let u := rounded S a
      .one (max ⌈(S : ℝ) * x⌉₊ u.root) u
  | .fork x a b =>
      let u := rounded S a
      let v := rounded S b
      .fork (max ⌈(S : ℝ) * x⌉₊ (u.root + v.root)) u v

theorem rounded_feasible (S : ℕ) (t : Tree ℝ) : (rounded S t).Feasible := by
  induction t with
  | leaf => exact Nat.zero_le _
  | one _ _ ih => exact ⟨Nat.zero_le _, le_max_right _ _, ih⟩
  | fork _ _ _ il ir => exact ⟨Nat.zero_le _, le_max_right _ _, il, ir⟩

theorem rounded_majorizes (S : ℕ) (t : Tree ℝ) :
    Rel (fun x (n : ℕ) => (S : ℝ) * x ≤ n) t (rounded S t) := by
  induction t with
  | leaf x => exact .leaf (Nat.le_ceil _)
  | one x a ih =>
    apply Rel.one _ ih
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  | fork x a b il ir =>
    apply Rel.fork _ il ir
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))

theorem rounded_mono (S : ℕ) {t u : Tree ℝ} (h : Rel (· ≤ ·) t u) :
    Rel (· ≤ ·) (rounded S t) (rounded S u) := by
  have hs : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  induction h with
  | leaf xy => exact .leaf (Nat.ceil_mono (mul_le_mul_of_nonneg_left xy hs))
  | one xy _ ih =>
    exact .one (max_le_max (Nat.ceil_mono (mul_le_mul_of_nonneg_left xy hs)) ih.atRoot) ih
  | fork xy _ _ il ir =>
    exact .fork (max_le_max (Nat.ceil_mono (mul_le_mul_of_nonneg_left xy hs))
      (Nat.add_le_add il.atRoot ir.atRoot)) il ir

/-- Strict error bound. The scale and leaves are integers, so strictness
    saves a full cell in the budget of a normalized root. -/
theorem rounded_root_lt (S : ℕ) {t : Tree ℝ} (h : t.Feasible) :
    ((rounded S t).root : ℝ) < (S : ℝ) * t.root + t.leaves := by
  have hs : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  induction t with
  | leaf x =>
    simpa [rounded, root, leaves] using
      Nat.ceil_lt_add_one (mul_nonneg hs h : 0 ≤ (S : ℝ) * x)
  | one x a ih =>
    rcases h with ⟨hx, ha, hf⟩
    change (↑(max ⌈(S : ℝ) * x⌉₊ (rounded S a).root) : ℝ) < (S : ℝ) * x + a.leaves
    simp only [Nat.cast_max, max_lt_iff]
    have ha' := mul_le_mul_of_nonneg_left ha hs
    have hleaf : (1 : ℝ) ≤ a.leaves := by exact_mod_cast a.leaves_pos
    exact ⟨by linarith [Nat.ceil_lt_add_one (mul_nonneg hs hx)], by linarith [ih hf]⟩
  | fork x a b il ir =>
    rcases h with ⟨hx, hab, hf, hg⟩
    change (↑(max ⌈(S : ℝ) * x⌉₊ ((rounded S a).root + (rounded S b).root)) : ℝ)
      < (S : ℝ) * x + (↑(a.leaves + b.leaves) : ℝ)
    simp only [Nat.cast_max, Nat.cast_add, max_lt_iff]
    have hsum := mul_le_mul_of_nonneg_left hab hs
    rw [mul_add] at hsum
    have hleaf : (1 : ℝ) ≤ a.leaves := by exact_mod_cast a.leaves_pos
    have hleaf' : (0 : ℝ) ≤ b.leaves := Nat.cast_nonneg _
    exact ⟨by linarith [Nat.ceil_lt_add_one (mul_nonneg hs hx)], by linarith [il hf, ir hg]⟩

def withRoot (r : α) : Tree α → Tree α
  | .leaf _ => .leaf r
  | .one _ a => .one r a
  | .fork _ a b => .fork r a b

theorem root_withRoot (r : α) (t : Tree α) : (withRoot r t).root = r := by
  cases t <;> rfl

theorem feasible_withRoot {t : Tree ℕ} (h : t.Feasible) {k : ℕ} (hr : t.root ≤ k) :
    (withRoot k t).Feasible := by
  cases t with
  | leaf => exact Nat.zero_le _
  | one => exact ⟨Nat.zero_le _, h.2.1.trans hr, h.2.2⟩
  | fork => exact ⟨Nat.zero_le _, h.2.1.trans hr, h.2.2⟩

theorem Rel.replaceRoots {P : α → β → Prop} {t u} (h : Rel P t u) {x y} (hr : P x y) :
    Rel P (withRoot x t) (withRoot y u) := by
  cases h with
  | leaf => exact .leaf hr
  | one _ hc => exact .one hr hc
  | fork _ hl hr' => exact .fork hr hl hr'

theorem Rel.replaceRightRoot {P : α → β → Prop} {t u} (h : Rel P t u) {y}
    (hr : P t.root y) : Rel P t (withRoot y u) := by
  cases h with
  | leaf => exact .leaf hr
  | one _ hc => exact .one hr hc
  | fork _ hl hr' => exact .fork hr hl hr'

def budget (S : ℕ) (t : Tree α) : ℕ := S + t.leaves - 1

noncomputable def integerVector (S : ℕ) (t : Tree ℝ) : Tree ℕ :=
  withRoot (budget S t) (rounded S t)

theorem rounded_root_le_budget (S : ℕ) {t : Tree ℝ} (h : t.Feasible) (hr : t.root = 1) :
    (rounded S t).root ≤ budget S t := by
  have hlt := rounded_root_lt S h
  rw [hr, mul_one] at hlt
  have hn : (rounded S t).root < S + t.leaves := by exact_mod_cast hlt
  unfold budget
  omega

/-- The three properties needed at a single step of an arbitrary request history. -/
theorem integerVector_spec (S : ℕ) {t : Tree ℝ} (h : t.Feasible) (hr : t.root = 1) :
    (integerVector S t).root = S + t.leaves - 1 ∧
    (integerVector S t).Feasible ∧
    Rel (fun x (n : ℕ) => (S : ℝ) * x ≤ n) t (integerVector S t) := by
  have hbudget := rounded_root_le_budget S h hr
  have hmaj := rounded_majorizes S t
  exact ⟨root_withRoot .., feasible_withRoot (rounded_feasible S t) hbudget,
    hmaj.replaceRightRoot (hmaj.atRoot.trans (Nat.cast_le.mpr hbudget))⟩

/-- Rounding a history online preserves all pointwise demand increases. -/
theorem integerVector_mono (S : ℕ) {t u : Tree ℝ} (h : Rel (· ≤ ·) t u) :
    Rel (· ≤ ·) (integerVector S t) (integerVector S u) := by
  apply (rounded_mono S h).replaceRoots
  simp [budget, h.leaves_eq]

end Tree

/-- Rational demands with total one attaining the rounding overhead at the leaves.
    Summing leaf demands at every ancestor makes this vector legal on any tree
    with these leaves. -/
theorem sharp_ceiling_overhead (S L : ℕ) (hs : 0 < S) (hl : 0 < L) :
    ∃ r : Fin L → ℚ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i) = 1 ∧
      (∑ i, ⌈(S : ℚ) * r i⌉₊) = S + L - 1 := by
  let first : Fin L := ⟨0, hl⟩
  let b (i : Fin L) : ℕ := if i = first then S - 1 else 0
  let e : ℚ := 1 / L
  have hs' : (0 : ℚ) < S := by exact_mod_cast hs
  have hl' : (0 : ℚ) < L := by exact_mod_cast hl
  have hl1 : (1 : ℚ) ≤ L := by exact_mod_cast hl
  have he : 0 < e := one_div_pos.mpr hl'
  have he1 : e ≤ 1 := (div_le_one hl').mpr hl1
  have hel : (L : ℚ) * e = 1 := by simpa [e] using mul_inv_cancel₀ hl'.ne'
  have hb : (∑ i, b i) = S - 1 := by simp [b]
  have hbr : (∑ i, (b i : ℚ)) = (S : ℚ) - 1 := by
    rw [← Nat.cast_sum, hb, Nat.cast_sub hs, Nat.cast_one]
  have hceil (i : Fin L) : ⌈(b i : ℚ) + e⌉₊ = b i + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact ⟨lt_add_of_pos_right _ he, add_le_add_left he1 _⟩
  refine ⟨fun i => ((b i : ℚ) + e) / S, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) he.le) hs'.le
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, hbr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hel]
    rw [sub_add_cancel, mul_inv_cancel₀ hs'.ne']
  · have hx (i : Fin L) : (S : ℚ) * (((b i : ℚ) + e) / S) = (b i : ℚ) + e := by
      rw [mul_comm, div_mul_cancel₀ _ hs'.ne']
    simp only [hx, hceil, Finset.sum_add_distrib, hb, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega

end ResourceHierarchy.GridRounding
