import HierarchyMain
import HierarchyGrid
import HierarchyUpperTwo
import HierarchyLowerThreeHalves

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
