import HierarchyFlat
import HierarchyFinite

open Set

namespace ResourceHierarchy.Flat

open FiniteGame (Cell Request ValidHistory play play_legal nextHistory nextHistory_legal Local local_of_valid)

private theorem client_cases (i : Client) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

def clientPath (i : Client) : Path :=
  if i = 0 then [false, false] else if i = 1 then [false, true] else [true]

theorem clientPath_length (i : Client) : (clientPath i).length ≤ 2 := by
  rcases client_cases i with rfl | rfl | rfl <;> decide

def flatRequest (r : Demands) : Request := ⟨r 0, r 1, r 2⟩

theorem flatRequest_count (K : ℕ) (r : Demands) (i : Client) :
    (flatRequest r).count K (clientPath i) = r i := by
  rcases client_cases i with rfl | rfl | rfl <;> rfl

theorem flatRequest_bump (r : Demands) (i : Client) :
    (flatRequest r).precedes (flatRequest (bump r i)) ∧
    (flatRequest (bump r i)).total = (flatRequest r).total + 1 := by
  rcases client_cases i with rfl | rfl | rfl <;>
    simp [flatRequest, bump, Request.precedes, Request.total] <;> omega

def gridOwners (C K : ℕ) (S : Path → Set ℝ) : Ownership :=
  fun i => {x | x < C ∧ Cell K (S (clientPath i)) x}

theorem gridOwners_mono (C K : ℕ) {S T : Path → Set ℝ}
    (h : ∀ i : Client, S (clientPath i) ⊆ T (clientPath i)) (i : Client) :
    gridOwners C K S i ⊆ gridOwners C K T i := by
  rintro x ⟨hx, a, ha, hf, hi⟩
  exact ⟨hx, a, ha, hf, hi.trans (h i)⟩

theorem local_clients_disjoint {K : ℕ} {c : ℝ} {r : Request} {S : Path → Set ℝ}
    (h : Local K c r S) {i j : Client} (hne : i ≠ j) : Disjoint (S (clientPath i)) (S (clientPath j)) := by
  have hAQ := h.apart_top.mono h.left_sub (Subset.rfl : S [true] ⊆ S [true])
  have hBQ := h.apart_top.mono h.right_sub (Subset.rfl : S [true] ⊆ S [true])
  rcases client_cases i with rfl | rfl | rfl <;> rcases client_cases j with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact h.apart
  · exact hAQ
  · exact h.apart.symm
  · exact False.elim (hne rfl)
  · exact hBQ
  · exact hAQ.symm
  · exact hBQ.symm
  · exact False.elim (hne rfl)

theorem gridOwners_valid {C K : ℕ} {c : ℝ} (hK : 0 < K)
    (hc : c * (K : ℝ) < C + 1) {r : Demands} {S : Path → Set ℝ}
    (h : Local K c (flatRequest r) S) : ValidGrid C r (gridOwners C K S) := by
  constructor
  · intro i x hx
    exact hx.1
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact FiniteGame.separated_cells hK (local_clients_disjoint h hne) hx.2 hy.2
  · intro i
    by_cases hz : r i = 0
    · exact ⟨0, by simp [hz], by simp [hz, Block]⟩
    have hex := h.witness (clientPath i) (clientPath_length i)
    rw [flatRequest_count] at hex
    obtain ⟨first, hf, hs⟩ := FiniteGame.supported_block hK (Nat.pos_of_ne_zero hz) hc
      (h.pool (clientPath i) (clientPath_length i)) hex
    refine ⟨first, hf, ?_⟩
    intro x hx
    change first ≤ x ∧ x < first + r i at hx
    refine ⟨hx.2.trans_le hf, hs x ?_⟩
    simp [FiniteGame.block, hx.1, show x - first < r i by omega]

theorem flat_winning_of_simulation {C K d : ℕ} {c : ℝ} (hK : 0 < K) (hd : 2 ≤ d)
    (hc : c * (K : ℝ) < C + 1) {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ}
    (ho : Online A) (hsafe : ∀ r, Legal d r → ValidAllocation d c r (A r)) :
    ∀ remaining t r history, ValidHistory K history → history t = flatRequest r →
      (flatRequest r).total + remaining ≤ K →
      Winning C remaining r (gridOwners C K (A (play K history) t)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro t r history hh hnow _
    have hv := local_of_valid (t := t) hd (hsafe _ (play_legal hK hh))
    rw [hnow] at hv
    exact gridOwners_valid hK hc hv
  | succ remaining ih =>
    intro t r history hh hnow hbudget
    have hv := local_of_valid (t := t) hd (hsafe _ (play_legal hK hh))
    rw [hnow] at hv
    refine ⟨gridOwners_valid hK hc hv, ?_⟩
    intro i
    let req := flatRequest (bump r i)
    obtain ⟨hg, hinc⟩ := flatRequest_bump r i
    have hlimit : req.total + remaining ≤ K := by
      dsimp only [req]
      omega
    let extended := nextHistory history t req
    have hh' : ValidHistory K extended :=
      nextHistory_legal hh (by omega) (hnow.symm ▸ hg)
    have hnext : extended (t+1) = req := by
      simp [extended, nextHistory, Nat.not_succ_le_self]
    refine ⟨gridOwners C K (A (play K extended) (t+1)), ?_,
      ih (t+1) (bump r i) extended hh' hnext hlimit⟩
    apply gridOwners_mono
    intro j
    have hprefix := ho (play K history) (play K extended) t (by
      intro s hs
      funext path
      simp [play, extended, nextHistory, hs])
    rw [hprefix (clientPath j)]
    exact (hsafe _ (play_legal hK hh')).grows t (clientPath j) ((clientPath_length j).trans hd)

theorem starts_from_sufficient {C K d : ℕ} {c : ℝ} (hK : 3 ≤ K) (hd : 2 ≤ d)
    (hc : c * (K : ℝ) < C + 1) (hs : Sufficient d c) :
    ∃ S, Winning C (K - 3) (fun _ => 1) S := by
  obtain ⟨A, ho, hsafe⟩ := hs
  let r : Demands := fun _ => 1
  let h : ℕ → Request := fun _ => flatRequest r
  have he : (flatRequest r).total = 3 := rfl
  have hh : ValidHistory K h := ⟨fun _ => he ▸ hK, fun _ _ _ => Request.precedes_refl _⟩
  exact ⟨_, flat_winning_of_simulation (by omega) hd hc ho hsafe (K - 3) 0 r h hh rfl (by omega)⟩

end ResourceHierarchy.Flat
