import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite two-round game with three incomparable clients of equal demand.
Starts are real; the initial intervals are sorted using client symmetry.
After observing the chosen growing client the manager picks its new interval.
Previously allocated intervals belonging to the other clients stay fixed. -/

namespace ResourceHierarchy.TwoRoundFan

def Apart (x len y width : ℝ) : Prop := x + len ≤ y ∨ y + width ≤ x

def Extension (a b C u v : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s + (a+b) ≤ C ∧ Apart s (a+b) u a ∧ Apart s (a+b) v a

def Wins (a b C : ℝ) : Prop :=
  ∃ x y z : ℝ, 0 ≤ x ∧ x+a ≤ y ∧ y+a ≤ z ∧ z+a ≤ C ∧
    Extension a b C y z ∧ Extension a b C x z ∧ Extension a b C x y

/-- Exact capacity for the one-increment, two-round three-client game. -/
theorem wins_iff (a b C : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Wins a b C ↔ 3*a + min (2*b) (a+b) ≤ C := by
  constructor
  · rintro ⟨x, y, z, hx, hxy, hyz, hz, hl, _, hr⟩
    by_contra! h
    have hpair := min_le_left (2*b) (a+b)
    have hshared := min_le_right (2*b) (a+b)
    rcases hl with ⟨s, hs, hsc, hsy | hys, hsz | hzs⟩ <;>
      rcases hr with ⟨t, ht, htc, htx | hxt, hty | hyt⟩ <;> linarith
  · intro cap
    by_cases h : 2*b ≤ a+b
    · rw [min_eq_left h] at cap
      refine ⟨0, a+b, 2*a+b, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · exact ⟨0, le_rfl, by linarith, Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨a, ha.le, by linarith, Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨2*a+b, by linarith, by linarith, Or.inr (by linarith), Or.inr (by linarith)⟩
    · rw [min_eq_right (le_of_not_ge h)] at cap
      refine ⟨0, a, 2*a, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · exact ⟨3*a, by linarith, by linarith, Or.inr (by linarith), Or.inr (by linarith)⟩
      · exact ⟨3*a, by linarith, by linarith, Or.inr (by linarith), Or.inr (by linarith)⟩
      · exact ⟨3*a, by linarith, by linarith, Or.inr (by linarith), Or.inr (by linarith)⟩

end ResourceHierarchy.TwoRoundFan
