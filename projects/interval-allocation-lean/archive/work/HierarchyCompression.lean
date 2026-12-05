import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Linarith

namespace ResourceHierarchy.Compression

/-- A discrete half-open interval of cells. -/
def Block (start length : ℕ) : Set ℕ := {i | start ≤ i ∧ i < start + length}

def Outside (start length : ℕ) : Set ℕ := {i | i < start ∨ start + length ≤ i}

def contract (start length x : ℕ) : ℕ :=
  if x < start then x else if x < start + length then start else x - length

def expand (start length y : ℕ) : ℕ := if y < start then y else y + length

theorem contract_before {a j x : ℕ} (h : x ≤ a) : contract a j x = x := by
  by_cases hl : x < a
  · simp [contract, hl]
  · have he : x = a := by omega
    subst x
    by_cases hj : j = 0
    · simp [contract, hj]
    · simp [contract, show a < a + j by omega]

theorem contract_after {a j x : ℕ} (h : a + j ≤ x) : contract a j x = x - j := by
  simp [contract, show ¬x < a by omega, show ¬x < a + j by omega]

theorem contract_le_expand (a j x y : ℕ) : contract a j x ≤ y ↔ x ≤ expand a j y := by
  unfold contract expand
  by_cases h₁ : x < a <;> by_cases h₂ : x < a+j <;> by_cases h₃ : y < a <;>
    simp [h₁, h₂, h₃] <;> omega

theorem contract_monotone (a j : ℕ) : Monotone (contract a j) := by
  intro x y hxy
  have h := (contract_le_expand a j y (contract a j y)).mp le_rfl
  exact (contract_le_expand a j x (contract a j y)).mpr (hxy.trans h)

theorem contract_le_self (a j x : ℕ) : contract a j x ≤ x := by
  unfold contract
  by_cases h₁ : x < a <;> by_cases h₂ : x < a+j <;> simp [h₁,h₂] <;> omega

theorem self_sub_le_contract (a j x : ℕ) : x - j ≤ contract a j x := by
  unfold contract
  by_cases h₁ : x < a <;> by_cases h₂ : x < a+j <;> simp [h₁,h₂] <;> omega

theorem expand_outside (a j y : ℕ) : expand a j y ∈ Outside a j := by
  unfold expand Outside
  split <;> change ( _ < a ∨ a + j ≤ _) <;> omega

theorem contract_expand (a j y : ℕ) : contract a j (expand a j y) = y := by
  by_cases h : y < a
  · rw [expand, if_pos h, contract_before h.le]
  · rw [expand, if_neg h, contract_after (by omega)]
    omega

theorem expand_contract {a j x : ℕ} (hx : x ∈ Outside a j) :
    expand a j (contract a j x) = x := by
  rcases hx with hx | hx
  · rw [contract_before hx.le, expand, if_pos hx]
  · rw [contract_after hx, expand, if_neg (by omega)]
    omega

theorem contract_block_image (a j s n : ℕ) :
    contract a j '' (Block s n ∩ Outside a j) =
      Block (contract a j s) (contract a j (s + n) - contract a j s) := by
  have hse := contract_monotone a j (show s ≤ s + n by omega)
  ext y
  change (∃ x, ((s ≤ x ∧ x < s + n) ∧ x ∈ Outside a j) ∧ contract a j x = y) ↔
    contract a j s ≤ y ∧ y < contract a j s + (contract a j (s + n) - contract a j s)
  rw [Nat.add_sub_of_le hse, contract_le_expand, ← Nat.not_le, contract_le_expand, Nat.not_le]
  constructor
  · rintro ⟨x, ⟨hx, ho⟩, rfl⟩
    simpa only [expand_contract ho] using hx
  · intro hy
    exact ⟨expand a j y, ⟨hy, expand_outside a j y⟩, contract_expand a j y⟩

theorem contract_length_lower (a j s n : ℕ) :
    n - j ≤ contract a j (s + n) - contract a j s := by
  have h₁ := self_sub_le_contract a j (s + n)
  have h₂ := contract_le_self a j s
  omega

theorem contract_length_exact {a j s n : ℕ} (hd : Disjoint (Block s n) (Block a j)) :
    contract a j (s + n) - contract a j s = n := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hj : j = 0
  · subst j
    have h (x : ℕ) : contract a 0 x = x := by
      have h₁ := self_sub_le_contract a 0 x
      have h₂ := contract_le_self a 0 x
      omega
    rw [h, h]
    omega
  have hc : s + n ≤ a ∨ a + j ≤ s := by
    by_contra h
    push_neg at h
    have hs : max s a ∈ Block s n := by
      change s ≤ max s a ∧ max s a < s + n
      rw [max_lt_iff]
      exact ⟨le_max_left .., by omega, h.1⟩
    have ha : max s a ∈ Block a j := by
      change a ≤ max s a ∧ max s a < a + j
      rw [max_lt_iff]
      exact ⟨le_max_right .., h.2, by omega⟩
    exact Set.disjoint_left.mp hd hs ha
  rcases hc with hc | hc
  · rw [contract_before (show s ≤ a by omega), contract_before hc]
    omega
  · rw [contract_after hc, contract_after (show a + j ≤ s + n by omega)]
    omega

/-- The second deleted block starts at `b-j` after deleting the first one. -/
def contractTwo (a b j x : ℕ) : ℕ := contract (b - j) j (contract a j x)

def Remaining (a b j : ℕ) : Set ℕ := Outside a j ∩ Outside b j

theorem outside_second_iff {a b j x : ℕ} (hab : a + j ≤ b) (ho : x ∈ Outside a j) :
    contract a j x ∈ Outside (b - j) j ↔ x ∈ Outside b j := by
  change (contract a j x < b - j ∨ b - j + j ≤ contract a j x) ↔ (x < b ∨ b + j ≤ x)
  rcases ho with ho | ho
  · rw [contract_before ho.le]
    omega
  · rw [contract_after ho]
    omega

theorem contractTwo_monotone (a b j : ℕ) : Monotone (contractTwo a b j) :=
  (contract_monotone (b - j) j).comp (contract_monotone a j)

theorem contractTwo_injective_on {a b j : ℕ} (hab : a + j ≤ b) :
    Set.InjOn (contractTwo a b j) (Remaining a b j) := by
  intro x hx y hy hxy
  have hxs := (outside_second_iff hab hx.1).mpr hx.2
  have hys := (outside_second_iff hab hy.1).mpr hy.2
  unfold contractTwo at hxy
  have he₁ := congrArg (expand (b - j) j) hxy
  rw [expand_contract hxs, expand_contract hys] at he₁
  have he₂ := congrArg (expand a j) he₁
  rwa [expand_contract hx.1, expand_contract hy.1] at he₂

theorem contractTwo_images_disjoint {a b j : ℕ} (hab : a + j ≤ b) {S T : Set ℕ} (hd : Disjoint S T) :
    Disjoint (contractTwo a b j '' (S ∩ Remaining a b j))
      (contractTwo a b j '' (T ∩ Remaining a b j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, h₁⟩ ⟨y, hy, h₂⟩
  have he := contractTwo_injective_on hab hx.2 hy.2 (h₁.trans h₂.symm)
  exact Set.disjoint_left.mp hd hx.1 (he ▸ hy.1)

private theorem contractTwo_image_factor {a b j : ℕ} (hab : a + j ≤ b) (S : Set ℕ) :
    contractTwo a b j '' (S ∩ Remaining a b j) =
      contract (b - j) j '' ((contract a j '' (S ∩ Outside a j)) ∩ Outside (b - j) j) := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, h₁, h₂⟩, rfl⟩
    exact ⟨contract a j x, ⟨⟨x, ⟨hx, h₁⟩, rfl⟩, (outside_second_iff hab h₁).mpr h₂⟩, rfl⟩
  · rintro ⟨y, ⟨⟨x, ⟨hx, h₁⟩, rfl⟩, hy⟩, rfl⟩
    exact ⟨x, ⟨hx, h₁, (outside_second_iff hab h₁).mp hy⟩, rfl⟩

theorem contractTwo_block_image {a b j : ℕ} (hab : a + j ≤ b) (s n : ℕ) :
    contractTwo a b j '' (Block s n ∩ Remaining a b j) =
      Block (contractTwo a b j s) (contractTwo a b j (s + n) - contractTwo a b j s) := by
  have hse := contract_monotone a j (show s ≤ s + n by omega)
  rw [contractTwo_image_factor hab, contract_block_image, contract_block_image, Nat.add_sub_of_le hse]
  rfl

theorem contractTwo_capacity {a b j cap : ℕ} (hab : a + j ≤ b) (hcap : b + j ≤ cap) :
    contractTwo a b j '' (Block 0 cap ∩ Remaining a b j) = Block 0 (cap - 2 * j) := by
  rw [contractTwo_block_image hab]
  have hz : contractTwo a b j 0 = 0 := by
    unfold contractTwo
    rw [contract_before (Nat.zero_le a), contract_before (Nat.zero_le (b - j))]
  have he : contractTwo a b j cap = cap - 2 * j := by
    unfold contractTwo
    rw [contract_after (show a + j ≤ cap by omega), contract_after (show b - j + j ≤ cap - j by omega)]
    omega
  simp [hz, he]

private theorem contractTwo_length_left {a b j s n : ℕ} (hab : a+j ≤ b) (hsb : s+n ≤ b) :
    contractTwo a b j (s+n) - contractTwo a b j s = contract a j (s+n) - contract a j s := by
  have h₁ : contract a j (s+n) ≤ b-j := by
    simpa [contract_after hab] using contract_monotone a j hsb
  have h₂ := (contract_monotone a j (show s ≤ s+n by omega)).trans h₁
  unfold contractTwo
  rw [contract_before h₁, contract_before h₂]

private theorem contractTwo_length_right {a b j s n : ℕ} (has : a+j ≤ s) :
    contractTwo a b j (s+n) - contractTwo a b j s =
      contract (b-j) j ((s-j)+n) - contract (b-j) j (s-j) := by
  unfold contractTwo
  rw [contract_after has, contract_after (show a+j ≤ s+n by omega)]
  congr 2
  omega

theorem contractTwo_length_wall {a b j w s n : ℕ} (ha : a+j ≤ w) (hb : w < b)
    (hw : w ∉ Block s n) :
    n-j ≤ contractTwo a b j (s+n) - contractTwo a b j s := by
  change ¬ (s ≤ w ∧ w < s+n) at hw
  by_cases h : s+n ≤ w
  · rw [contractTwo_length_left (by omega) (by omega)]
    exact contract_length_lower a j s n
  · rw [contractTwo_length_right (by omega)]
    exact contract_length_lower (b-j) j (s-j) n

theorem contractTwo_length_exact {a b j s n : ℕ} (hj : 0 < j) (hab : a+j ≤ b)
    (h₁ : Disjoint (Block s n) (Block a j)) (h₂ : Disjoint (Block s n) (Block b j)) :
    contractTwo a b j (s+n) - contractTwo a b j s = n := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases h : s+n ≤ b
  · rw [contractTwo_length_left hab h, contract_length_exact h₁]
  · have hbs : b+j ≤ s := by
      by_contra hh
      have hs : max s b ∈ Block s n := ⟨le_max_left .., max_lt (by omega) (by omega)⟩
      have hb : max s b ∈ Block b j := ⟨le_max_right .., max_lt (by omega) (by omega)⟩
      exact Set.disjoint_left.mp h₂ hs hb
    rw [contractTwo_length_right (by omega), contract_after (show (b-j)+j ≤ (s-j)+n by omega),
      contract_after (show (b-j)+j ≤ s-j by omega)]
    omega

end ResourceHierarchy.Compression
