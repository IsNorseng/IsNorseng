import HierarchyMain
import lower

namespace ResourceHierarchy

open HierarchicalAllocation.Lower

private inductive Branch where
  | growFirst
  | growSecond
  | growSibling

private def weights (a b q : ℚ) : Path → ℚ
  | [] => 1
  | [false] => a + b
  | [true] => q
  | [false, false] => a
  | [false, true] => b
  | _ => 0

private def vector (a b q : ℚ) (p : Path) : ℝ := weights a b q p

private theorem vector_nonnegative {a b q : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hb : 0 ≤ (b : ℝ)) (hq : 0 ≤ (q : ℝ)) :
    Nonnegative (vector a b q) := by
  intro p
  cases p with
  | nil => norm_num [vector, weights]
  | cons u t =>
    cases t with
    | nil =>
      cases u
      · simpa [vector, weights] using add_nonneg ha hb
      · exact hq
    | cons v t =>
      cases t with
      | nil => cases u <;> cases v <;> simp [vector, weights, ha, hb]
      | cons w t => cases u <;> cases v <;> simp [vector, weights]

private theorem vector_respects_tree {d : ℕ} {a b q : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hb : 0 ≤ (b : ℝ)) (hq : 0 ≤ (q : ℝ))
    (htotal : (a : ℝ) + b + q ≤ 1) : RespectsTree d (vector a b q) := by
  intro p _
  cases p with
  | nil => simpa [vector, weights] using htotal
  | cons u t =>
    cases t with
    | nil => cases u <;> simp [vector, weights, hq]
    | cons v t =>
      cases t with
      | nil => cases u <;> cases v <;> simp [vector, weights, ha, hb]
      | cons w t => cases u <;> cases v <;> simp [vector, weights]

private theorem vector_le {a b q a' b' q' : ℚ}
    (ha : (a : ℝ) ≤ a') (hb : (b : ℝ) ≤ b') (hq : (q : ℝ) ≤ q') (p : Path) :
    vector a b q p ≤ vector a' b' q' p := by
  cases p with
  | nil => exact le_rfl
  | cons u t =>
    cases t with
    | nil =>
      cases u
      · simpa [vector, weights] using add_le_add ha hb
      · exact hq
    | cons v t =>
      cases t with
      | nil => cases u <;> cases v <;> simp [vector, weights, ha, hb]
      | cons w t => cases u <;> cases v <;> simp [vector, weights]

private def terminal : Branch → Path → ℝ
  | .growFirst => vector (2 / 3) (1 / 3) 0
  | .growSecond => vector (1 / 3) (2 / 3) 0
  | .growSibling => vector (1 / 3) (1 / 3) (1 / 3)

private def demand (b : Branch) (t : ℕ) : Path → ℝ :=
  if t = 0 then vector 0 0 0
  else if t = 1 then vector (1 / 3) (1 / 3) 0
  else terminal b

private theorem demand_legal (d : ℕ) (b : Branch) : Legal d (demand b) := by
  refine { root := ?_, nonnegative := ?_, tree := ?_, growth := ?_, rational := ?_ }
  · intro t
    unfold demand
    split
    · norm_num [vector, weights]
    split
    · norm_num [vector, weights]
    cases b <;> norm_num [terminal, vector, weights]
  · intro t
    unfold demand
    split
    · apply vector_nonnegative <;> norm_num
    split
    · apply vector_nonnegative <;> norm_num
    cases b <;> apply vector_nonnegative <;> norm_num
  · intro t
    unfold demand
    split
    · apply vector_respects_tree <;> norm_num
    split
    · apply vector_respects_tree <;> norm_num
    cases b <;> apply vector_respects_tree <;> norm_num
  · intro p t u htu
    by_cases ht0 : t = 0
    · by_cases hu0 : u = 0
      · simp [demand, ht0, hu0]
      by_cases hu1 : u = 1
      · simp only [demand, if_pos ht0, if_neg hu0, if_pos hu1]
        apply vector_le <;> norm_num
      simp only [demand, if_pos ht0, if_neg hu0, if_neg hu1]
      cases b <;> apply vector_le <;> norm_num
    have hu0 : u ≠ 0 := by omega
    by_cases ht1 : t = 1
    · by_cases hu1 : u = 1
      · simp [demand, ht1, hu1]
      simp only [demand, if_neg ht0, if_pos ht1, if_neg hu0, if_neg hu1]
      cases b <;> apply vector_le <;> norm_num
    have hu1 : u ≠ 1 := by omega
    simp [demand, ht0, ht1, hu0, hu1]
  · intro t p
    unfold demand
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    cases b <;> exact ⟨_, rfl⟩

private theorem histories_agree (a b : Branch) (t : ℕ) (ht : t ≤ 1) :
    demand a t = demand b t := by
  have h : t = 0 ∨ t = 1 := by omega
  rcases h with rfl | rfl <;> simp [demand]

private theorem segment_at {d : ℕ} {c : ℝ} {r : ℕ → Path → ℝ} {X : ℕ → Path → Set ℝ}
    (hValid : ValidAllocation d c r X) (t : ℕ) (p : Path) (hp : p.length ≤ d)
    {len : ℝ} (hLen : r t p = len) (hPositive : 0 < len) :
    ∃ s : Segment, s.Fits c len ∧ s.cells ⊆ X t p := by
  obtain ⟨l, hl⟩ := hValid.witness t p hp
  let s : Segment := ⟨l, l + len⟩
  have hSub : s.cells ⊆ X t p := by simpa [s, Segment.cells, hLen] using hl
  exact ⟨s, Segment.fits_of_subset hPositive (by dsimp [s]; linarith)
    (hSub.trans (hValid.pool t p hp)), hSub⟩

/-- A node, two children, and the node's sibling force capacity at least 4/3.
This adversary embeds in every complete binary tree of depth at least two. -/
theorem necessary_four_thirds {d : ℕ} {c : ℝ} (hd : 2 ≤ d) :
    Sufficient d c → 4 / 3 ≤ c := by
  rintro ⟨X, hOnline, hValid⟩
  have valid (b : Branch) := hValid (demand b) (demand_legal d b)
  have hRoot : ([] : Path).length < d := by simp; omega
  have hParent : ([false] : Path).length < d := by simp; omega
  have hFirstLen : ([false, false] : Path).length ≤ d := hd
  have hSecondLen : ([false, true] : Path).length ≤ d := hd
  have hParentLen : ([false] : Path).length ≤ d := hParent.le
  have hSiblingLen : ([true] : Path).length ≤ d := hParent.le
  have small : (0 : ℝ) < 1 / 3 := by norm_num
  have large : (0 : ℝ) < 2 / 3 := by norm_num
  obtain ⟨a, ha, haOwn⟩ := segment_at (valid .growFirst) 1 [false, false] hFirstLen
    (by norm_num [demand, vector, weights]) small
  obtain ⟨b, hb, hbOwn⟩ := segment_at (valid .growFirst) 1 [false, true] hSecondLen
    (by norm_num [demand, vector, weights]) small
  obtain ⟨upA, huA, huAOwn⟩ := segment_at (valid .growFirst) 2 [false, false] hFirstLen
    (by norm_num [demand, terminal, vector, weights]) large
  obtain ⟨upB, huB, huBOwn⟩ := segment_at (valid .growSecond) 2 [false, true] hSecondLen
    (by norm_num [demand, terminal, vector, weights]) large
  obtain ⟨p, hp, hpOwn⟩ := segment_at (valid .growSibling) 2 [false] hParentLen
    (by norm_num [demand, terminal, vector, weights]) large
  obtain ⟨q, hq, hqOwn⟩ := segment_at (valid .growSibling) 2 [true] hSiblingLen
    (by norm_num [demand, terminal, vector, weights]) small
  have hRetained (branch : Branch) (path : Path) (hPath : path.length ≤ d) :
      X (demand .growFirst) 1 path ⊆ X (demand branch) 2 path := by
    rw [hOnline (demand .growFirst) (demand branch) 1
      (histories_agree .growFirst branch) path]
    exact (valid branch).grows 1 path hPath
  have hLeafDisjoint (branch : Branch) (t : ℕ) :
      Disjoint (X (demand branch) t [false, false]) (X (demand branch) t [false, true]) :=
    (valid branch).siblings t [false] hParent
  have hRootDisjoint :
      Disjoint (X (demand .growSibling) 2 [false]) (X (demand .growSibling) 2 [true]) :=
    (valid .growSibling).siblings 2 [] hRoot
  have hOldFirst : a.cells ⊆ X (demand .growSibling) 2 [false] :=
    (haOwn.trans (hRetained .growSibling [false, false] hFirstLen)).trans
      ((valid .growSibling).nested 2 [false] [false, false] hFirstLen ⟨[false], rfl⟩)
  have hOldSecond : b.cells ⊆ X (demand .growSibling) 2 [false] :=
    (hbOwn.trans (hRetained .growSibling [false, true] hSecondLen)).trans
      ((valid .growSibling).nested 2 [false] [false, true] hSecondLen ⟨[true], rfl⟩)
  exact four_thirds ha hb huA huB hp hq
    (Set.disjoint_of_subset haOwn hbOwn (hLeafDisjoint .growFirst 1))
    (Set.disjoint_of_subset huAOwn (hbOwn.trans (hRetained .growFirst [false, true] hSecondLen))
      (hLeafDisjoint .growFirst 2))
    (Set.disjoint_of_subset huBOwn (haOwn.trans (hRetained .growSecond [false, false] hFirstLen))
      (hLeafDisjoint .growSecond 2).symm)
    (Set.disjoint_of_subset hqOwn hOldFirst hRootDisjoint.symm)
    (Set.disjoint_of_subset hqOwn hOldSecond hRootDisjoint.symm)
    (Set.disjoint_of_subset hpOwn hqOwn hRootDisjoint)

end ResourceHierarchy
