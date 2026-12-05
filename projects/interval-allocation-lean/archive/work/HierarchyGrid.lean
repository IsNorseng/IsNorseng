import HierarchyMain
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring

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
