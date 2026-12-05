import ResourceHierarchy

namespace ResourceHierarchy.Flat

abbrev Client := Fin 3
abbrev Demands := Client → ℕ
abbrev Ownership := Client → Set ℕ

def Block (start length : ℕ) : Set ℕ := {i | start ≤ i ∧ i < start + length}

structure ValidGrid (capacity : ℕ) (r : Demands) (S : Ownership) : Prop where
  pool : ∀ i x, x ∈ S i → x < capacity
  separate : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  witness : ∀ i, ∃ first, first + r i ≤ capacity ∧ Block first (r i) ⊆ S i

def bump (r : Demands) (i : Client) : Demands := Function.update r i (r i + 1)

def Winning (capacity : ℕ) : ℕ → Demands → Ownership → Prop
  | 0, r, S => ValidGrid capacity r S
  | remaining + 1, r, S => ValidGrid capacity r S ∧
      ∀ i, ∃ U, (∀ j, S j ⊆ U j) ∧ Winning capacity remaining (bump r i) U

theorem Winning.valid {capacity n : ℕ} {r : Demands} {S : Ownership}
    (h : Winning capacity n r S) : ValidGrid capacity r S := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

end ResourceHierarchy.Flat
