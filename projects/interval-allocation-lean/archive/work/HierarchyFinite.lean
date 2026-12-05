import ResourceHierarchy

open Set

namespace ResourceHierarchy.FiniteGame

structure Position where
  left : ℕ
  right : ℕ
  other : ℕ
  leftMask : ℕ
  rightMask : ℕ
  parentMask : ℕ
  otherMask : ℕ
  deriving Inhabited

def emptyPosition : Position := ⟨0, 0, 0, 0, 0, 0, 0⟩

def Position.total (p : Position) : ℕ := p.left + p.right + p.other

def block (start length : ℕ) : ℕ := (2 ^ length - 1) <<< start

def options (capacity length owned forbidden : ℕ) : List ℕ :=
  let xs := (List.range (capacity + 1 - length)).map (fun first => block first length)
  if xs.any (fun x => x &&& owned == x) then [owned]
  else (xs.filter (fun x => x &&& forbidden == 0)).map (· ||| owned)

def traceOne (capacity budget : ℕ) (p : Position) : Bool :=
  let possible := fun l forbidden => !(options capacity l 0 forbidden).isEmpty
  possible (budget - p.right - p.other) (p.rightMask ||| p.otherMask) &&
  possible (budget - p.left - p.other) (p.leftMask ||| p.otherMask) &&
  possible (budget - p.other) p.otherMask &&
  possible (budget - p.left - p.right) p.parentMask

def nextLeft (capacity : ℕ) (p : Position) : List Position :=
  (options capacity (p.left + 1) p.leftMask (p.rightMask ||| p.otherMask)).flatMap fun a =>
    (options capacity (p.left + 1 + p.right) (p.parentMask ||| a) p.otherMask).map fun b =>
      {p with left := p.left + 1, leftMask := a, parentMask := b}

def nextRight (capacity : ℕ) (p : Position) : List Position :=
  (options capacity (p.right + 1) p.rightMask (p.leftMask ||| p.otherMask)).flatMap fun a =>
    (options capacity (p.left + (p.right + 1)) (p.parentMask ||| a) p.otherMask).map fun b =>
      {p with right := p.right + 1, rightMask := a, parentMask := b}

def nextOther (capacity : ℕ) (p : Position) : List Position :=
  (options capacity (p.other + 1) p.otherMask p.parentMask).map fun a =>
    {p with other := p.other + 1, otherMask := a}

def wins (capacity budget : ℕ) : ℕ → Position → Bool
  | 0, _ => true
  | fuel + 1, p =>
    if p.total ≥ budget then true
    else traceOne capacity budget p &&
      (nextOther capacity p).any (wins capacity budget fuel) &&
      (nextLeft capacity p).any (wins capacity budget fuel) &&
      (nextRight capacity p).any (wins capacity budget fuel)

end ResourceHierarchy.FiniteGame

namespace ResourceHierarchy.FiniteGame

def Cell (budget : ℕ) (S : Set ℝ) (i : ℕ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ⌊a * (budget : ℝ)⌋₊ = i ∧
    Ioo a (a + 1 / (budget : ℝ)) ⊆ S

def Supports (budget : ℕ) (S : Set ℝ) (mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → Cell budget S i

theorem support_zero (budget : ℕ) (S : Set ℝ) : Supports budget S 0 := by
  intro i hi
  simp at hi

theorem Supports.mono {budget mask : ℕ} {S T : Set ℝ} (h : Supports budget S mask)
    (hst : S ⊆ T) : Supports budget T mask := by
  intro i hi
  obtain ⟨a, ha, hf, hs⟩ := h i hi
  exact ⟨a, ha, hf, hs.trans hst⟩

theorem Supports.join {budget m n : ℕ} {S : Set ℝ} (hm : Supports budget S m)
    (hn : Supports budget S n) : Supports budget S (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

theorem scaled_end {budget length : ℕ} (hk : 0 < budget) (a : ℝ) :
    (a + (length : ℝ) / (budget : ℝ)) * (budget : ℝ) = a * budget + length := by
  rw [add_mul, div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]

theorem separated_cells {budget i : ℕ} (hk : 0 < budget) {S T : Set ℝ}
    (hd : Disjoint S T) (hS : Cell budget S i) (hT : Cell budget T i) : False := by
  have hkr : (0 : ℝ) < budget := by exact_mod_cast hk
  obtain ⟨a, ha, hf, hs⟩ := hS
  obtain ⟨b, hb, hg, ht⟩ := hT
  have hsep := Set.Ioo_disjoint_Ioo.mp (hd.mono hs ht)
  have hpos : (0 : ℝ) < 1 / budget := one_div_pos.mpr hkr
  have h : a + 1 / (budget : ℝ) ≤ b ∨ b + 1 / (budget : ℝ) ≤ a := by
    rw [min_le_iff] at hsep
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at hsep
      rcases hsep with h | h
      · exact Or.inl h
      · linarith
    · rw [max_eq_left hba] at hsep
      rcases hsep with h | h
      · linarith
      · exact Or.inr h
  rcases h with h | h
  · have h' := Nat.floor_le_floor (mul_le_mul_of_nonneg_right h hkr.le)
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      scaled_end hk, Nat.floor_add_natCast (mul_nonneg ha hkr.le), hf, hg] at h'
    omega
  · have h' := Nat.floor_le_floor (mul_le_mul_of_nonneg_right h hkr.le)
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      scaled_end hk, Nat.floor_add_natCast (mul_nonneg hb hkr.le), hf, hg] at h'
    omega

theorem Supports.separate {budget m n : ℕ} (hk : 0 < budget) {S T : Set ℝ}
    (hm : Supports budget S m) (hn : Supports budget T n) (hd : Disjoint S T) :
    m &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hm' : m.testBit i <;> cases hn' : n.testBit i <;> simp
  exact separated_cells hk hd (hm _ hm') (hn _ hn')

theorem supported_block {capacity budget length : ℕ} {c : ℝ} {S : Set ℝ}
    (hk : 0 < budget) (hl : 0 < length) (hc : c * (budget : ℝ) < capacity + 1)
    (hpool : S ⊆ Ioo 0 c)
    (hex : ∃ a, Ioo a (a + (length : ℝ) / (budget : ℝ)) ⊆ S) :
    ∃ first, first + length ≤ capacity ∧ Supports budget S (block first length) := by
  obtain ⟨a, ha⟩ := hex
  have hkr : (0 : ℝ) < budget := by exact_mod_cast hk
  have hlr : (0 : ℝ) < length := by exact_mod_cast hl
  have hpos : 0 < (length : ℝ) / (budget : ℝ) := div_pos hlr hkr
  obtain ⟨ha0, ha1⟩ := (Set.Ioo_subset_Ioo_iff (by linarith)).mp (ha.trans hpool)
  have hsc := mul_nonneg ha0 hkr.le
  refine ⟨⌊a * (budget : ℝ)⌋₊, ?_, ?_⟩
  · have hp := (mul_le_mul_of_nonneg_right ha1 hkr.le).trans_lt hc
    rw [scaled_end hk] at hp
    have hp' : ⌊a * (budget : ℝ) + length⌋₊ < capacity + 1 :=
      (Nat.floor_lt (show 0 ≤ a * (budget : ℝ) + length by positivity)).2 (by simpa using hp)
    rw [Nat.floor_add_natCast hsc] at hp'
    omega
  · intro i hi
    simp only [block, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq] at hi
    let j := i - ⌊a * (budget : ℝ)⌋₊
    have hj : j < length := hi.2
    have hfloor : ⌊(a + (j : ℝ) / (budget : ℝ)) * (budget : ℝ)⌋₊ = i := by
      rw [scaled_end hk, Nat.floor_add_natCast hsc]
      exact Nat.add_sub_of_le hi.1
    refine ⟨a + (j : ℝ) / (budget : ℝ), by positivity, hfloor, ?_⟩
    apply (Set.Ioo_subset_Ioo ?_ ?_).trans ha
    · exact le_add_of_nonneg_right (by positivity)
    · have hjr : (j : ℝ) + 1 ≤ length := by exact_mod_cast hj
      have hdiv := div_le_div_of_nonneg_right hjr hkr.le
      rw [add_div] at hdiv
      linarith

theorem supplied_option {capacity budget length owned forbidden : ℕ} {c : ℝ} {S : Set ℝ}
    (hk : 0 < budget) (hl : 0 < length) (hc : c * (budget : ℝ) < capacity + 1)
    (hpool : S ⊆ Ioo 0 c) (hex : ∃ a, Ioo a (a + (length : ℝ) / (budget : ℝ)) ⊆ S)
    (hown : Supports budget S owned)
    (hd : ∀ m, Supports budget S m → m &&& forbidden = 0) :
    ∃ new ∈ options capacity length owned forbidden, Supports budget S new := by
  obtain ⟨first, hfirst, hblock⟩ := supported_block hk hl hc hpool hex
  unfold options
  dsimp only
  split
  · exact ⟨owned, by simp, hown⟩
  · refine ⟨block first length ||| owned, ?_, hblock.join hown⟩
    apply List.mem_map.mpr
    refine ⟨block first length, List.mem_filter.mpr ⟨?_, by simpa using hd _ hblock⟩, rfl⟩
    exact List.mem_map.mpr ⟨first, List.mem_range.mpr (by omega), rfl⟩

structure Request where
  a : ℕ
  b : ℕ
  q : ℕ

def Request.total (r : Request) : ℕ := r.a + r.b + r.q

def Position.request (p : Position) : Request := ⟨p.left, p.right, p.other⟩

def Request.precedes (r s : Request) : Prop := r.a ≤ s.a ∧ r.b ≤ s.b ∧ r.q ≤ s.q

theorem Request.precedes_refl (r : Request) : r.precedes r := ⟨le_rfl, le_rfl, le_rfl⟩

theorem Request.precedes_trans {r s t : Request} (h : r.precedes s) (h' : s.precedes t) :
    r.precedes t := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

def Request.count (budget : ℕ) (r : Request) : Path → ℕ
  | [] => budget
  | [false] => r.a + r.b
  | [true] => r.q
  | [false, false] => r.a
  | [false, true] => r.b
  | _ => 0

theorem Request.count_mono {r s : Request} (h : r.precedes s) (budget : ℕ) (p : Path) :
    r.count budget p ≤ s.count budget p := by
  rcases h with ⟨ha, hb, hq⟩
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · rfl
  · cases x <;> simp [Request.count, add_le_add ha hb, hq]
  · cases x <;> cases y <;> simp [Request.count, ha, hb]
  · cases x <;> cases y <;> simp [Request.count]

theorem Request.count_tree {r : Request} {budget : ℕ} (hb : r.total ≤ budget) (p : Path) :
    r.count budget (p ++ [false]) + r.count budget (p ++ [true]) ≤ r.count budget p := by
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · exact hb
  · cases x <;> simp [Request.count]
  · cases x <;> cases y <;> simp [Request.count]
  · cases x <;> cases y <;> simp [Request.count]

structure ValidHistory (budget : ℕ) (history : ℕ → Request) : Prop where
  budget_ok : ∀ t, (history t).total ≤ budget
  grows : ∀ s t, s ≤ t → (history s).precedes (history t)

noncomputable def play (budget : ℕ) (history : ℕ → Request) (t : ℕ) (p : Path) : ℝ :=
  ((history t).count budget p : ℝ) / (budget : ℝ)

theorem play_legal {budget d : ℕ} {history : ℕ → Request} (hk : 0 < budget)
    (hh : ValidHistory budget history) : Legal d (play budget history) := by
  have hkr : (0 : ℝ) < budget := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [play, Request.count, hkr.ne']
  · intro t p
    unfold play
    positivity
  · intro t p _
    have hh' := (history t).count_tree (hh.budget_ok t) p
    unfold play
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh') hkr.le
  · intro p s t hst
    have hh' := Request.count_mono (hh.grows s t hst) budget p
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh') hkr.le
  · intro t p
    refine ⟨((history t).count budget p : ℚ) / budget, ?_⟩
    push_cast
    rfl

def nextHistory (history : ℕ → Request) (t : ℕ) (r : Request) (u : ℕ) : Request :=
  if u ≤ t then history u else r

theorem nextHistory_legal {budget t : ℕ} {history : ℕ → Request} (hh : ValidHistory budget history)
    {r : Request} (hr : r.total ≤ budget) (hg : (history t).precedes r) :
    ValidHistory budget (nextHistory history t r) := by
  constructor
  · intro s
    unfold nextHistory
    split
    · exact hh.budget_ok s
    · exact hr
  · intro s u hsu
    by_cases hu : u ≤ t
    · simp only [nextHistory, if_pos hu, if_pos (hsu.trans hu)]
      exact hh.grows s u hsu
    · simp only [nextHistory, if_neg hu]
      split
      · rename_i hs
        exact Request.precedes_trans (hh.grows s t hs) hg
      · exact r.precedes_refl

structure Match (budget : ℕ) (S : Path → Set ℝ) (p : Position) : Prop where
  a : Supports budget (S [false, false]) p.leftMask
  b : Supports budget (S [false, true]) p.rightMask
  parent : Supports budget (S [false]) p.parentMask
  other : Supports budget (S [true]) p.otherMask

structure Local (budget : ℕ) (c : ℝ) (r : Request) (S : Path → Set ℝ) : Prop where
  pool : ∀ path, path.length ≤ 2 → S path ⊆ Ioo 0 c
  witness : ∀ path, path.length ≤ 2 → ∃ x, Ioo x (x + (r.count budget path : ℝ) / budget) ⊆ S path
  left_sub : S [false, false] ⊆ S [false]
  right_sub : S [false, true] ⊆ S [false]
  apart : Disjoint (S [false, false]) (S [false, true])
  apart_top : Disjoint (S [false]) (S [true])

theorem local_of_valid {budget d t : ℕ} (hd : 2 ≤ d) {c : ℝ} {history : ℕ → Request}
    {A : ℕ → Path → Set ℝ} (hv : ValidAllocation d c (play budget history) A) :
    Local budget c (history t) (A t) := by
  refine ⟨fun path h => hv.pool t path (h.trans hd), fun path h => hv.witness t path (h.trans hd),
    hv.nested t [false] [false, false] hd ⟨[false], rfl⟩,
    hv.nested t [false] [false, true] hd ⟨[true], rfl⟩, ?_, ?_⟩
  · exact hv.siblings t [false] (by simp; omega)
  · exact hv.siblings t [] (by simp; omega)

theorem Match.advance {budget d t : ℕ} (hd : 2 ≤ d) {c : ℝ}
    {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ} (ho : Online A)
    {history : ℕ → Request} {r : Request} {p : Position}
    (hm : Match budget (A (play budget history) t) p)
    (hv : ValidAllocation d c (play budget (nextHistory history t r))
      (A (play budget (nextHistory history t r)))) :
    Match budget (A (play budget (nextHistory history t r)) (t + 1)) p := by
  have eq := ho (play budget history) (play budget (nextHistory history t r)) t (by
    intro s hs
    funext path
    simp only [play, nextHistory, if_pos hs])
  have move (path : Path) (hpath : path.length ≤ 2) :
      A (play budget history) t path ⊆ A (play budget (nextHistory history t r)) (t + 1) path := by
    rw [eq path]
    exact hv.grows t path (hpath.trans hd)
  exact ⟨hm.a.mono (move _ (by decide)), hm.b.mono (move _ (by decide)),
    hm.parent.mono (move _ (by decide)), hm.other.mono (move _ (by decide))⟩

theorem Supports.separate_join {budget m n k : ℕ} (hk : 0 < budget) {S T U : Set ℝ}
    (hm : Supports budget S m) (hn : Supports budget T n) (hp : Supports budget U k)
    (ht : Disjoint S T) (hu : Disjoint S U) : m &&& (n ||| k) = 0 := by
  rw [Nat.and_or_distrib_left, hm.separate hk hn ht, hm.separate hk hp hu]
  rfl

theorem response_left {capacity budget : ℕ} {c : ℝ} (hk : 0 < budget)
    (hc : c * (budget : ℝ) < capacity + 1) {S : Path → Set ℝ} {p : Position}
    (hv : Local budget c ⟨p.left + 1, p.right, p.other⟩ S) (hm : Match budget S p) :
    ∃ new ∈ nextLeft capacity p, new.request = ⟨p.left + 1, p.right, p.other⟩ ∧ Match budget S new := by
  obtain ⟨a, ha, ha'⟩ := supplied_option hk (by omega : 0 < p.left + 1) hc
    (hv.pool [false, false] (by decide)) (hv.witness [false, false] (by decide)) hm.a
    (fun _ hx => hx.separate_join hk hm.b hm.other hv.apart (hv.apart_top.mono hv.left_sub Subset.rfl))
  obtain ⟨b, hb, hb'⟩ := supplied_option hk (by omega : 0 < p.left + 1 + p.right) hc
    (hv.pool [false] (by decide)) (hv.witness [false] (by decide)) (hm.parent.join (ha'.mono hv.left_sub))
    (fun _ hx => hx.separate hk hm.other hv.apart_top)
  refine ⟨{p with left := p.left + 1, leftMask := a, parentMask := b}, ?_, rfl, ⟨ha', hm.b, hb', hm.other⟩⟩
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem response_right {capacity budget : ℕ} {c : ℝ} (hk : 0 < budget)
    (hc : c * (budget : ℝ) < capacity + 1) {S : Path → Set ℝ} {p : Position}
    (hv : Local budget c ⟨p.left, p.right + 1, p.other⟩ S) (hm : Match budget S p) :
    ∃ new ∈ nextRight capacity p, new.request = ⟨p.left, p.right + 1, p.other⟩ ∧ Match budget S new := by
  obtain ⟨a, ha, ha'⟩ := supplied_option hk (by omega : 0 < p.right + 1) hc
    (hv.pool [false, true] (by decide)) (hv.witness [false, true] (by decide)) hm.b
    (fun _ hx => hx.separate_join hk hm.a hm.other hv.apart.symm
      (hv.apart_top.mono hv.right_sub Subset.rfl))
  obtain ⟨b, hb, hb'⟩ := supplied_option hk (by omega : 0 < p.left + (p.right + 1)) hc
    (hv.pool [false] (by decide)) (hv.witness [false] (by decide)) (hm.parent.join (ha'.mono hv.right_sub))
    (fun _ hx => hx.separate hk hm.other hv.apart_top)
  refine ⟨{p with right := p.right + 1, rightMask := a, parentMask := b}, ?_, rfl, ⟨hm.a, ha', hb', hm.other⟩⟩
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem response_other {capacity budget : ℕ} {c : ℝ} (hk : 0 < budget)
    (hc : c * (budget : ℝ) < capacity + 1) {S : Path → Set ℝ} {p : Position}
    (hv : Local budget c ⟨p.left, p.right, p.other + 1⟩ S) (hm : Match budget S p) :
    ∃ new ∈ nextOther capacity p, new.request = ⟨p.left, p.right, p.other + 1⟩ ∧ Match budget S new := by
  obtain ⟨a, ha, ha'⟩ := supplied_option hk (by omega : 0 < p.other + 1) hc
    (hv.pool [true] (by decide)) (hv.witness [true] (by decide)) hm.other
    (fun _ hx => hx.separate hk hm.parent hv.apart_top.symm)
  refine ⟨{p with other := p.other + 1, otherMask := a}, ?_, rfl, ⟨hm.a, hm.b, hm.parent, ha'⟩⟩
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem terminal_tests {capacity budget : ℕ} {c : ℝ} (hk : 0 < budget)
    (hc : c * (budget : ℝ) < capacity + 1) {p : Position} (hp : p.total < budget)
    (access : ∀ r, p.request.precedes r → r.total ≤ budget →
      ∃ S, Local budget c r S ∧ Match budget S p) : traceOne capacity budget p = true := by
  have leftPos : 0 < budget - p.right - p.other := by unfold Position.total at hp; omega
  have rightPos : 0 < budget - p.left - p.other := by unfold Position.total at hp; omega
  have parentPos : 0 < budget - p.other := by unfold Position.total at hp; omega
  have otherPos : 0 < budget - p.left - p.right := by unfold Position.total at hp; omega
  let rL : Request := ⟨budget - p.right - p.other, p.right, p.other⟩
  let rR : Request := ⟨p.left, budget - p.left - p.other, p.other⟩
  let rQ : Request := ⟨p.left, p.right, budget - p.left - p.right⟩
  have hL : p.request.precedes rL ∧ rL.total ≤ budget := by
    unfold Position.total at hp
    refine ⟨⟨?_, le_rfl, le_rfl⟩, ?_⟩ <;> dsimp [Position.request, rL, Request.total] <;> omega
  have hR : p.request.precedes rR ∧ rR.total ≤ budget := by
    unfold Position.total at hp
    refine ⟨⟨le_rfl, ?_, le_rfl⟩, ?_⟩ <;> dsimp [Position.request, rR, Request.total] <;> omega
  have hQ : p.request.precedes rQ ∧ rQ.total ≤ budget := by
    unfold Position.total at hp
    refine ⟨⟨le_rfl, le_rfl, ?_⟩, ?_⟩ <;> dsimp [Position.request, rQ, Request.total] <;> omega
  obtain ⟨SL, hl, ml⟩ := access rL hL.1 hL.2
  obtain ⟨SR, hr, mr⟩ := access rR hR.1 hR.2
  obtain ⟨SQ, hq, mq⟩ := access rQ hQ.1 hQ.2
  obtain ⟨_, hsl, _⟩ := supplied_option hk leftPos hc
    (hl.pool [false, false] (by decide)) (hl.witness [false, false] (by decide)) (support_zero budget _)
    (fun _ hx => hx.separate_join hk ml.b ml.other hl.apart (hl.apart_top.mono hl.left_sub Subset.rfl))
  obtain ⟨_, hsr, _⟩ := supplied_option hk rightPos hc
    (hr.pool [false, true] (by decide)) (hr.witness [false, true] (by decide)) (support_zero budget _)
    (fun _ hx => hx.separate_join hk mr.a mr.other hr.apart.symm (hr.apart_top.mono hr.right_sub Subset.rfl))
  obtain ⟨_, hsq, _⟩ := supplied_option hk otherPos hc
    (hq.pool [true] (by decide)) (hq.witness [true] (by decide)) (support_zero budget _)
    (fun _ hx => hx.separate hk mq.parent hq.apart_top.symm)
  have hplen : rL.count budget [false] = budget - p.other := by
    unfold Position.total at hp
    dsimp [rL, Request.count]
    omega
  have hpw := hl.witness [false] (by decide)
  rw [hplen] at hpw
  obtain ⟨_, hsp, _⟩ := supplied_option hk parentPos hc
    (hl.pool [false] (by decide)) hpw (support_zero budget _)
    (fun _ hx => hx.separate hk ml.other hl.apart_top)
  have test {x : ℕ} {xs : List ℕ} (hm : x ∈ xs) : (!xs.isEmpty) = true := by
    cases xs <;> simp_all
  simp [traceOne, test hsl, test hsr, test hsp, test hsq]

theorem wins_of_simulation {capacity budget d : ℕ} {c : ℝ} (hk : 0 < budget) (hd : 2 ≤ d)
    (hc : c * (budget : ℝ) < capacity + 1) {A : (ℕ → Path → ℝ) → ℕ → Path → Set ℝ}
    (ho : Online A) (hsafe : ∀ r, Legal d r → ValidAllocation d c r (A r)) :
    ∀ fuel t p history, ValidHistory budget history → history t = p.request →
      Match budget (A (play budget history) t) p → wins capacity budget fuel p = true := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro t p history hh hnow hm
    rw [wins]
    split
    · rfl
    · rename_i hp'
      have hp : p.total < budget := Nat.lt_of_not_le hp'
      have future (r : Request) (hg : p.request.precedes r) (hb : r.total ≤ budget) :
          let h := nextHistory history t r
          ValidHistory budget h ∧ h (t + 1) = r ∧
          Local budget c r (A (play budget h) (t + 1)) ∧
          Match budget (A (play budget h) (t + 1)) p := by
        dsimp only
        have hl := nextHistory_legal hh hb (hnow.symm ▸ hg)
        have hnext : nextHistory history t r (t + 1) = r := by
          simp [nextHistory, Nat.not_succ_le_self]
        have hv := hsafe _ (play_legal hk hl)
        have hloc := local_of_valid (t := t + 1) hd hv
        rw [hnext] at hloc
        exact ⟨hl, hnext, hloc, hm.advance hd ho hv⟩
      have htest := terminal_tests hk hc hp (fun r hg hb =>
        let h := future r hg hb
        ⟨_, h.2.2.1, h.2.2.2⟩)
      have branch (r : Request) (hg : p.request.precedes r) (hb : r.total ≤ budget)
          (responses : List Position)
          (fit : ∀ S, Local budget c r S → Match budget S p →
            ∃ new ∈ responses, new.request = r ∧ Match budget S new) :
          responses.any (wins capacity budget fuel) = true := by
        obtain ⟨hl, hnext, hloc, hmatch⟩ := future r hg hb
        obtain ⟨new, hmem, hreq, hnew⟩ := fit _ hloc hmatch
        exact List.any_eq_true.mpr ⟨new, hmem, ih _ new _ hl (hnext.trans hreq.symm) hnew⟩
      have hother := branch ⟨p.left, p.right, p.other + 1⟩
        ⟨le_rfl, le_rfl, Nat.le_succ _⟩ (by dsimp [Request.total]; unfold Position.total at hp; omega)
        (nextOther capacity p) (fun _ => response_other hk hc)
      have hleft := branch ⟨p.left + 1, p.right, p.other⟩
        ⟨Nat.le_succ _, le_rfl, le_rfl⟩ (by dsimp [Request.total]; unfold Position.total at hp; omega)
        (nextLeft capacity p) (fun _ => response_left hk hc)
      have hright := branch ⟨p.left, p.right + 1, p.other⟩
        ⟨le_rfl, Nat.le_succ _, le_rfl⟩ (by dsimp [Request.total]; unfold Position.total at hp; omega)
        (nextRight capacity p) (fun _ => response_right hk hc)
      simp [htest, hother, hleft, hright]

theorem wins_of_sufficient {capacity budget d : ℕ} {c : ℝ} (hk : 0 < budget) (hd : 2 ≤ d)
    (hc : c * (budget : ℝ) < capacity + 1) (h : Sufficient d c) (fuel : ℕ) :
    wins capacity budget fuel emptyPosition = true := by
  obtain ⟨A, ho, hsafe⟩ := h
  let h0 := fun (_ : ℕ) => emptyPosition.request
  have hlegal : ValidHistory budget h0 := by
    refine ⟨fun _ => Nat.zero_le _, fun _ _ _ => Request.precedes_refl _⟩
  have hmatch : Match budget (A (play budget h0) 0) emptyPosition :=
    ⟨support_zero budget _, support_zero budget _, support_zero budget _, support_zero budget _⟩
  exact wins_of_simulation hk hd hc ho hsafe fuel 0 _ h0 hlegal rfl hmatch

end ResourceHierarchy.FiniteGame
