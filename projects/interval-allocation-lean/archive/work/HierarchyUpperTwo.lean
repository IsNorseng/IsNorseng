import HierarchyMain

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
