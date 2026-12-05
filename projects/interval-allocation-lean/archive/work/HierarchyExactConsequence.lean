import HierarchyFlatBridge

open scoped BigOperators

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
