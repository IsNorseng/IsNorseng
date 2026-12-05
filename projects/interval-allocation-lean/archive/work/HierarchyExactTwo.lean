import HierarchyExactConsequence
import HierarchyFlatLower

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
