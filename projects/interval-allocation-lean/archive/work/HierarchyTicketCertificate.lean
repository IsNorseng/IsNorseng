import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

namespace ResourceHierarchy.Tickets

/-- Ticket identifiers in the word 1,2,3,1, in zero-based indexing. -/
def label (position : Fin 4) : Fin 3 :=
  if position.val = 0 ∨ position.val = 3 then 0 else
    if position.val = 1 then 1 else 2

def covered (tickets : Finset (Fin 3)) (start : Fin 4) : Prop :=
  start.val + tickets.card ≤ 4 ∧
  ∀ k : Fin 4, start.val ≤ k.val → k.val < start.val + tickets.card →
    label k ∈ tickets

instance (s : Finset (Fin 3)) (a : Fin 4) : Decidable (covered s a) := by
  unfold covered
  infer_instance

/-- Every subset has a consecutive run of at least its cardinality.
The empty set is included with a run of length zero. -/
theorem word_covers : ∀ s : Finset (Fin 3), ∃ a : Fin 4, covered s a := by decide

/-- An open unit-cell index is strictly outside this two-cell block. -/
def avoids (blockStart : Fin 2) (cell : Fin 3) : Prop :=
  cell.val < blockStart.val ∨ blockStart.val + 2 ≤ cell.val

instance (p : Fin 2) (x : Fin 3) : Decidable (avoids p x) := by
  unfold avoids
  infer_instance

/-- Initial witnesses: the parent has two consecutive cells beginning at p.
Its two children have distinct cells a,b. The first continuation needs a cell
q for the parent's sibling, outside all three old witnesses. The second and
third continuations need a two-cell block avoiding the OTHER child's old cell.
Already these necessary conditions for the three responses are incompatible. -/
theorem no_three_cell_response :
    ∀ (p : Fin 2) (a b : Fin 3), a ≠ b →
      ¬ ((∃ q : Fin 3, avoids p q ∧ q ≠ a ∧ q ≠ b) ∧
         (∃ u : Fin 2, avoids u b) ∧ (∃ v : Fin 2, avoids v a)) := by decide

end ResourceHierarchy.Tickets
