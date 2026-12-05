import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HierarchicalAllocation.Lower

structure Segment where
  left : ℝ
  right : ℝ

def Segment.cells (s : Segment) : Set ℝ := Set.Ioo s.left s.right

def Segment.Fits (s : Segment) (c length : ℝ) : Prop :=
  0 ≤ s.left ∧ s.right ≤ c ∧ s.right - s.left = length

theorem Segment.fits_of_subset {s : Segment} {c length : ℝ}
    (hpos : 0 < length) (hlen : s.right - s.left = length)
    (hsub : s.cells ⊆ Set.Ioo 0 c) : s.Fits c length := by
  have hlt : s.left < s.right := by linarith
  refine ⟨?_, ?_, hlen⟩
  · by_contra hleft
    have hleft : s.left < 0 := lt_of_not_ge hleft
    have hmin : s.left < min 0 s.right := lt_min hleft hlt
    let p := (s.left + min 0 s.right) / 2
    have hpmin : p < min 0 s.right := by dsimp [p]; linarith
    have hp : p ∈ s.cells :=
      ⟨by dsimp [p]; linarith, lt_of_lt_of_le hpmin (min_le_right _ _)⟩
    exact (not_lt_of_ge (le_of_lt (lt_of_lt_of_le hpmin (min_le_left _ _)))) (hsub hp).1
  · by_contra hright
    have hright : c < s.right := lt_of_not_ge hright
    have hmax : max c s.left < s.right := max_lt hright hlt
    let p := (max c s.left + s.right) / 2
    have hpmax : max c s.left < p := by dsimp [p]; linarith
    have hp : p ∈ s.cells :=
      ⟨lt_of_le_of_lt (le_max_right _ _) hpmax, by dsimp [p]; linarith⟩
    exact (not_lt_of_ge (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hpmax))) (hsub hp).2

private theorem separated {s t : Segment} (hs : s.left < s.right)
    (ht : t.left < t.right) (hd : Disjoint s.cells t.cells) :
    s.right ≤ t.left ∨ t.right ≤ s.left := by
  by_cases hst : s.right ≤ t.left
  · exact Or.inl hst
  by_cases hts : t.right ≤ s.left
  · exact Or.inr hts
  have hmax : max s.left t.left < min s.right t.right :=
    lt_min (max_lt hs (lt_of_not_ge hst)) (max_lt (lt_of_not_ge hts) ht)
  let p := (max s.left t.left + min s.right t.right) / 2
  have hpmax : max s.left t.left < p := by dsimp [p]; linarith
  have hpmin : p < min s.right t.right := by dsimp [p]; linarith
  have hpS : p ∈ s.cells :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hpmax, lt_of_lt_of_le hpmin (min_le_left _ _)⟩
  have hpT : p ∈ t.cells :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hpmax, lt_of_lt_of_le hpmin (min_le_right _ _)⟩
  exact (Set.disjoint_left.mp hd hpS hpT).elim

private theorem order_three (old : Fin 3 → Segment) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      (old i).left ≤ (old j).left ∧ (old j).left ≤ (old k).left := by
  rcases le_total (old 0).left (old 1).left with h01 | h10
  · rcases le_total (old 1).left (old 2).left with h12 | h21
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · rcases le_total (old 0).left (old 2).left with h02 | h20
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
  · rcases le_total (old 0).left (old 2).left with h02 | h20
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    · rcases le_total (old 1).left (old 2).left with h12 | h21
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩

/-- Three equal requests share one past. Each proposed enlargement must avoid the
other two requests' old intervals. Compare the two extreme enlargements. -/
theorem three_branch_bound {c a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (old fresh : Fin 3 → Segment)
    (hOld : ∀ i, (old i).Fits c a) (hFresh : ∀ i, (fresh i).Fits c b)
    (hOldDisjoint : Pairwise fun i j => Disjoint (old i).cells (old j).cells)
    (hFreshDisjoint : ∀ i j, i ≠ j → Disjoint (fresh i).cells (old j).cells) :
    min (3 * a + b) (a + 2 * b) ≤ c := by
  by_cases hlarge : 3 * a + b ≤ c
  · exact (min_le_left _ _).trans hlarge
  have oldPositive (i : Fin 3) : (old i).left < (old i).right := by
    have hlen := (hOld i).2.2
    linarith
  have freshPositive (i : Fin 3) : (fresh i).left < (fresh i).right := by
    have hlen := (hFresh i).2.2
    linarith
  obtain ⟨i, j, k, hij, hjk, hik, hLeftIJ, hLeftJK⟩ := order_three old
  have horderIJ : (old i).right ≤ (old j).left := by
    rcases separated (oldPositive i) (oldPositive j) (hOldDisjoint hij) with h | h
    · exact h
    · linarith [oldPositive j]
  have horderJK : (old j).right ≤ (old k).left := by
    rcases separated (oldPositive j) (oldPositive k) (hOldDisjoint hjk) with h | h
    · exact h
    · linarith [oldPositive k]
  have hPacking (s : Segment) (hs : s.Fits c b)
      (hi : s.right ≤ (old i).left ∨ (old i).right ≤ s.left)
      (hj : s.right ≤ (old j).left ∨ (old j).right ≤ s.left)
      (hk : s.right ≤ (old k).left ∨ (old k).right ≤ s.left) : False := by
    obtain ⟨hxi, hyi, hwi⟩ := hOld i
    obtain ⟨hxj, hyj, hwj⟩ := hOld j
    obtain ⟨hxk, hyk, hwk⟩ := hOld k
    obtain ⟨hxs, hys, hws⟩ := hs
    rcases hi with hi | hi
    · apply hlarge
      linarith
    rcases hj with hj | hj
    · apply hlarge
      linarith
    rcases hk with hk | hk
    · apply hlarge
      linarith
    · apply hlarge
      linarith
  have hLeft : (fresh i).right ≤ (old j).left := by
    have hiJ := separated (freshPositive i) (oldPositive j) (hFreshDisjoint i j hij)
    rcases hiJ with h | h
    · exact h
    · have hOwn : (old i).right ≤ (fresh i).left := by linarith [oldPositive j]
      have hiK := separated (freshPositive i) (oldPositive k) (hFreshDisjoint i k hik)
      exact (hPacking (fresh i) (hFresh i) (Or.inr hOwn) (Or.inr h) hiK).elim
  have hRight : (old j).right ≤ (fresh k).left := by
    have hkJ := separated (freshPositive k) (oldPositive j) (hFreshDisjoint k j hjk.symm)
    rcases hkJ with h | h
    · have hOwn : (fresh k).right ≤ (old k).left := by linarith [oldPositive j]
      have hkI := separated (freshPositive k) (oldPositive i) (hFreshDisjoint k i hik.symm)
      exact (hPacking (fresh k) (hFresh k) hkI (Or.inl h) (Or.inl hOwn)).elim
    · exact h
  apply (min_le_right _ _).trans
  obtain ⟨hxi, hyi, hwi⟩ := hFresh i
  obtain ⟨hxj, hyj, hwj⟩ := hOld j
  obtain ⟨hxk, hyk, hwk⟩ := hFresh k
  linarith

/-- A first request of 1/4 at each of three incomparable vertices, followed
in each branch by increasing just one to 1/2, requires capacity 5/4. -/
theorem three_branch_five_fourths {c : ℝ} (old fresh : Fin 3 → Segment)
    (hOld : ∀ i, (old i).Fits c (1 / 4)) (hFresh : ∀ i, (fresh i).Fits c (1 / 2))
    (hOldDisjoint : Pairwise fun i j => Disjoint (old i).cells (old j).cells)
    (hFreshDisjoint : ∀ i j, i ≠ j → Disjoint (fresh i).cells (old j).cells) :
    5 / 4 ≤ c := by
  have hb := three_branch_bound (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 2) old fresh hOld hFresh hOldDisjoint hFreshDisjoint
  have h₁ : (3 : ℝ) * (1 / 4) + 1 / 2 = 5 / 4 := by norm_num
  have h₂ : (1 : ℝ) / 4 + 2 * (1 / 2) = 5 / 4 := by norm_num
  rwa [h₁, h₂, min_self] at hb

private theorem four_thirds_of_ordered {c : ℝ} {a b upA upB p q : Segment}
    (ha : a.Fits c (1 / 3)) (hb : b.Fits c (1 / 3))
    (huA : upA.Fits c (2 / 3)) (huB : upB.Fits c (2 / 3))
    (hp : p.Fits c (2 / 3)) (hq : q.Fits c (1 / 3))
    (hab : a.right ≤ b.left)
    (duA : Disjoint upA.cells b.cells) (duB : Disjoint upB.cells a.cells)
    (dqa : Disjoint q.cells a.cells) (dqb : Disjoint q.cells b.cells)
    (dpq : Disjoint p.cells q.cells) : 4 / 3 ≤ c := by
  by_contra hc
  obtain ⟨haL, haR, haW⟩ := ha
  obtain ⟨hbL, hbR, hbW⟩ := hb
  obtain ⟨huAL, huAR, huAW⟩ := huA
  obtain ⟨huBL, huBR, huBW⟩ := huB
  obtain ⟨hpL, hpR, hpW⟩ := hp
  obtain ⟨hqL, hqR, hqW⟩ := hq
  have hUpALeft : upA.right ≤ b.left := by
    rcases separated (by linarith : upA.left < upA.right)
      (by linarith : b.left < b.right) duA with h | h
    · exact h
    · exfalso
      apply hc
      linarith
  have hUpBRight : a.right ≤ upB.left := by
    rcases separated (by linarith : upB.left < upB.right)
      (by linarith : a.left < a.right) duB with h | h
    · exfalso
      apply hc
      linarith
    · exact h
  have hqAfterA : a.right ≤ q.left := by
    rcases separated (by linarith : q.left < q.right)
      (by linarith : a.left < a.right) dqa with h | h
    · exfalso
      apply hc
      linarith
    · exact h
  have hqBeforeB : q.right ≤ b.left := by
    rcases separated (by linarith : q.left < q.right)
      (by linarith : b.left < b.right) dqb with h | h
    · exact h
    · exfalso
      apply hc
      linarith
  rcases separated (by linarith : p.left < p.right)
    (by linarith : q.left < q.right) dpq with h | h
  · apply hc
    linarith
  · apply hc
    linarith

/-- The two initial leaf witnesses are retained. Two continuations grow
one leaf. A third requests space for the parent's sibling. -/
theorem four_thirds {c : ℝ} {a b upA upB p q : Segment}
    (ha : a.Fits c (1 / 3)) (hb : b.Fits c (1 / 3))
    (huA : upA.Fits c (2 / 3)) (huB : upB.Fits c (2 / 3))
    (hp : p.Fits c (2 / 3)) (hq : q.Fits c (1 / 3))
    (dab : Disjoint a.cells b.cells)
    (duA : Disjoint upA.cells b.cells) (duB : Disjoint upB.cells a.cells)
    (dqa : Disjoint q.cells a.cells) (dqb : Disjoint q.cells b.cells)
    (dpq : Disjoint p.cells q.cells) : 4 / 3 ≤ c := by
  have hapos : a.left < a.right := by linarith [ha.2.2]
  have hbpos : b.left < b.right := by linarith [hb.2.2]
  rcases separated hapos hbpos dab with hab | hba
  · exact four_thirds_of_ordered ha hb huA huB hp hq hab duA duB dqa dqb dpq
  · exact four_thirds_of_ordered hb ha huB huA hp hq hba duB duA dqb dqa dpq

end HierarchicalAllocation.Lower
