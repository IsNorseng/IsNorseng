import HierarchyMain

namespace ResourceHierarchy

private def truncateTrace (d : ℕ) (r : ℕ → Path → ℝ) (t : ℕ) (p : Path) : ℝ :=
  if p.length ≤ d then r t p else 0

private theorem legal_truncateTrace {d e : ℕ} {r : ℕ → Path → ℝ}
    (hr : Legal d r) : Legal e (truncateTrace d r) := by
  have nonneg (t : ℕ) (p : Path) : 0 ≤ truncateTrace d r t p := by
    by_cases h : p.length ≤ d
    · simpa [truncateTrace, h] using hr.nonnegative t p
    · simp [truncateTrace, h]
  refine ⟨fun t => by simp [truncateTrace, hr.root t], nonneg, ?_, ?_, ?_⟩
  · intro t p _
    by_cases h : p.length < d
    · have h' : p.length + 1 ≤ d := by omega
      simpa [truncateTrace, h.le, h'] using hr.tree t p h
    · have h' : ¬ p.length + 1 ≤ d := by omega
      simpa [truncateTrace, h'] using nonneg t p
  · intro p s t hst
    by_cases h : p.length ≤ d <;> simp [truncateTrace, h, hr.growth p hst]
  · intro t p
    by_cases h : p.length ≤ d
    · simpa [truncateTrace, h] using hr.rational t p
    · exact ⟨0, by simp [truncateTrace, h]⟩

/-- Any strategy for the deeper complete binary tree also works on its truncation. -/
theorem sufficient_of_le_depth {d e : ℕ} {c : ℝ}
    (hde : d ≤ e) (he : Sufficient e c) : Sufficient d c := by
  obtain ⟨A, hA, hvalid⟩ := he
  refine ⟨fun r => A (truncateTrace d r), ?_, ?_⟩
  · intro r r' t h p
    apply hA _ _ t _ p
    intro s hs
    funext q
    simp [truncateTrace, h s hs]
  · intro r hr
    have h := hvalid _ (legal_truncateTrace hr)
    refine ⟨h.root, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t p hp => h.pool t p (hp.trans hde)
    · exact fun t p q hq hb => h.nested t p q (hq.trans hde) hb
    · exact fun t p hp => h.siblings t p (hp.trans_le hde)
    · exact fun t p hp => h.grows t p (hp.trans hde)
    · intro t p hp
      simpa [truncateTrace, hp] using h.witness t p (hp.trans hde)

end ResourceHierarchy
