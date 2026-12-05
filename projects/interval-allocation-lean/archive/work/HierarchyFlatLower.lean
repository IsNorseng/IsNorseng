import HierarchyFlat
import HierarchyCompression

open Set Finset
open scoped BigOperators

namespace ResourceHierarchy.Flat

private def grow (r : Demands) (i : Client) (n : ℕ) : Demands :=
  Function.update r i (r i + n)

private theorem grow_zero (r : Demands) (i : Client) : grow r i 0 = r := by
  funext k
  by_cases hk : k = i <;> simp [grow, hk]

private theorem grow_bump (r : Demands) (i : Client) (n : ℕ) :
    grow (bump r i) i n = grow r i (n + 1) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [grow, bump, Nat.add_assoc, Nat.add_comm 1 n]
  · simp [grow, bump, hk]

private theorem grow_trace {C R : ℕ} {r : Demands} {o : Ownership}
    (h : Winning C R r o) (i : Client) :
    ∃ O : ℕ → Ownership, O 0 = o ∧
      (∀ j ≤ R, Winning C (R-j) (grow r i j) (O j)) ∧
      (∀ j < R, ∀ k, O j k ⊆ O (j+1) k) := by
  induction R generalizing r o with
  | zero =>
    refine ⟨fun _ ↦ o, rfl, ?_, by omega⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa [grow_zero] using h
  | succ R ih =>
    obtain ⟨u, hou, hu⟩ := h.2 i
    obtain ⟨T, hT0, hT, hstep⟩ := ih hu
    let O : ℕ → Ownership | 0 => o | j+1 => T j
    refine ⟨O, rfl, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [O, grow_zero] using h
      | succ j =>
        have ht := hT j (by omega)
        rw [grow_bump] at ht
        simpa [O] using ht
    · intro j hj k
      cases j with
      | zero => simpa [O, hT0] using hou k
      | succ j => exact hstep j (by omega) k

private theorem trace_mono {R : ℕ} (O : ℕ → Ownership)
    (hs : ∀ j < R, ∀ k, O j k ⊆ O (j+1) k)
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ R) (k : Client) : O u k ⊆ O v k := by
  induction v with
  | zero =>
    have : u = 0 := by omega
    subst u
    exact Set.Subset.rfl
  | succ v ih =>
    by_cases ha : u = v+1
    · subst u; exact Set.Subset.rfl
    · exact (ih (by omega) (by omega)).trans (hs v (by omega) k)

private theorem block_before_of_start {a b u v : ℕ} (hb : 0 < v)
    (hstart : a ≤ b) (hsep : Disjoint (Block a u) (Block b v)) : a + u ≤ b := by
  by_contra! hn
  exact Set.disjoint_left.mp hsep (show b ∈ Block a u from ⟨hstart, hn⟩)
    (show b ∈ Block b v from ⟨le_rfl, by omega⟩)

private theorem order_three (b : Client → ℕ) (hinj : Function.Injective b) :
    ∃ i j k : Client, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ b i < b j ∧ b j < b k := by
  have h01 : b 0 ≠ b 1 := fun h ↦ (by decide : (0 : Client) ≠ 1) (hinj h)
  have h02 : b 0 ≠ b 2 := fun h ↦ (by decide : (0 : Client) ≠ 2) (hinj h)
  have h12 : b 1 ≠ b 2 := fun h ↦ (by decide : (1 : Client) ≠ 2) (hinj h)
  by_cases h1 : b 0 < b 1 <;> by_cases h2 : b 0 < b 2 <;> by_cases h3 : b 1 < b 2
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h1, h3⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h2, by omega⟩
  · omega
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h1⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h2⟩
  · omega
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h3, by omega⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem sum_three (r : Demands) {i j k : Client}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ a, r a = r i + r j + r k := by
  classical
  have hi : i ∉ ({j,k} : Finset Client) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset Client) := by simp [hjk]
  have hcard : ({i,j,k} : Finset Client).card = Fintype.card Client := by
    simp [Finset.card_insert_of_not_mem hi, Finset.card_insert_of_not_mem hj]
  have hall : ({i,j,k} : Finset Client) = Finset.univ := Finset.eq_univ_of_card _ hcard
  rw [← hall, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton]
  omega

private theorem separated_blocks {C : ℕ} {r : Demands} {o : Ownership}
    (hv : ValidGrid C r o) (hp : ∀ i, 0 < r i) :
    ∃ b : Client → ℕ, ∃ i j k : Client, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      b i + r i ≤ b j ∧ b j + r j ≤ b k ∧ b k + r k ≤ C ∧
      ∀ a, Block (b a) (r a) ⊆ o a := by
  choose b hb ho using hv.witness
  have hinj : Function.Injective b := by
    intro i j h
    by_contra hn
    have hm₁ : b i ∈ Block (b i) (r i) := ⟨le_rfl, by have := hp i; omega⟩
    have hm₂ : b i ∈ Block (b j) (r j) := ⟨h.ge, by have := hp j; omega⟩
    exact Set.disjoint_left.mp (hv.separate i j hn) (ho i hm₁) (ho j hm₂)
  obtain ⟨i, j, k, hij, hik, hjk, hij', hjk'⟩ := order_three b hinj
  refine ⟨b, i, j, k, hij, hik, hjk, ?_, ?_, hb k, ho⟩
  · exact block_before_of_start (hp j) hij'.le
      ((hv.separate i j hij).mono (ho i) (ho j))
  · exact block_before_of_start (hp k) hjk'.le
      ((hv.separate j k hjk).mono (ho j) (ho k))

private theorem block_either_side {a n x : ℕ} (h : x ∉ Block a n) :
    a + n ≤ x ∨ x < a := by
  change ¬(a ≤ x ∧ x < a+n) at h
  omega

private def fitsSide (left : Bool) (wall start len : ℕ) : Prop :=
  if left then start+len ≤ wall else wall < start

private theorem exists_wall {C R : ℕ} {r : Demands} {o : Ownership}
    (hv : ValidGrid C r o) (hp : ∀ i, 0 < r i) (hc : C < (∑ i, r i)+2*R) :
    ∃ i j : Client, ∃ wall a reach : ℕ, ∃ left : Bool,
      i ≠ j ∧ wall ∈ o j ∧ Block a (r i) ⊆ o i ∧ fitsSide left wall a (r i) ∧
      0 < reach ∧ reach ≤ R ∧
      ∀ first, first+r i+reach ≤ C → ¬ fitsSide left wall first (r i+reach) := by
  obtain ⟨b, i, j, k, hij, hik, hjk, hleft, hright, hcap, hb⟩ := separated_blocks hv hp
  have hsum := sum_three r hij hik hjk
  have hposj := hp j
  have hleftmem : b j ∈ o j := hb j ⟨le_rfl, by omega⟩
  have hrmem : b j+r j-1 ∈ o j := hb j ⟨by omega, by omega⟩
  by_cases hsplit : b j < r i + R
  · refine ⟨i,j,b j,b i,b j-r i+1,true,hij,hleftmem,hb i,hleft,by omega,by omega,?_⟩
    intro a _
    simp [fitsSide]
    omega
  · refine ⟨k,j,b j+r j-1,b k,C-(b j+r j)-r k+1,false,hjk.symm,hrmem,hb k,?_,by omega,by omega,?_⟩
    · simp [fitsSide]; omega
    · intro a ha
      simp [fitsSide]
      omega

private theorem block_mono_length {a n m : ℕ} (h : n ≤ m) : Block a n ⊆ Block a m := by
  intro x hx
  exact ⟨hx.1, hx.2.trans_le (Nat.add_le_add_left h _)⟩

/-- One recipient has to use two witnesses separated by a permanent wall. -/
private theorem forced_split {C R : ℕ} {r : Demands} {o : Ownership}
    (h : Winning C R r o) (hp : ∀ i, 0 < r i) (hc : C < (∑ i, r i)+2*R) :
    ∃ i b : Client, ∃ wall lo hi j : ℕ, ∃ u : Ownership,
      i ≠ b ∧ wall ∈ u b ∧ Block lo j ⊆ u i ∧ Block hi j ⊆ u i ∧
      lo+j ≤ wall ∧ wall < hi ∧ hi+j ≤ C ∧ 0 < j ∧ j ≤ R ∧
      Winning C (R-j) (grow r i j) u := by
  classical
  obtain ⟨i,b,wall,first,reach,left,hib,hwall,hfirst,hside,hreach,hreachR,hcannot⟩ :=
    exists_wall h.valid hp hc
  obtain ⟨O, hO0, hO, hstep⟩ := grow_trace h i
  have hval (n : ℕ) (hn : n ≤ R) := (hO n hn).valid
  have hwitness (n : ℕ) (hn : n ≤ R) : ∃ a, a+r i+n ≤ C ∧ Block a (r i+n) ⊆ O n i := by
    obtain ⟨a, hc, hs⟩ := (hval n hn).witness i
    exact ⟨a, by simpa [grow, Nat.add_assoc] using hc, by simpa [grow] using hs⟩
  let escapes (n : ℕ) := 0<n ∧ n≤R ∧ ∃ a, a+r i+n≤C ∧
    Block a (r i+n) ⊆ O n i ∧ ¬fitsSide left wall a (r i+n)
  have hext : ∃ n, escapes n := by
    obtain ⟨a, ha, hsub⟩ := hwitness reach hreachR
    exact ⟨reach,hreach,hreachR,a,ha,hsub,hcannot a ha⟩
  let j := Nat.find hext
  have hj : escapes j := Nat.find_spec hext
  obtain ⟨hjpos,hjR,new,hncap,hnsub,hnside⟩ := hj
  have oldWitness : ∃ a, Block a (r i+(j-1)) ⊆ O (j-1) i ∧ fitsSide left wall a (r i+(j-1)) := by
    by_cases hj1 : j=1
    · refine ⟨first, ?_, ?_⟩
      · simpa [hj1, hO0] using hfirst
      · simpa [hj1] using hside
    · obtain ⟨a,hacap,ha⟩ := hwitness (j-1) (by omega)
      refine ⟨a,ha,?_⟩
      by_contra hh
      exact (Nat.find_min hext (show j-1 < Nat.find hext by change j-1<j; omega))
        ⟨by omega, by omega, a, hacap, ha, hh⟩
  obtain ⟨old, hosub, hoside⟩ := oldWitness
  have hw : wall ∈ O j b := trace_mono O hstep (Nat.zero_le j) hjR b (by simpa [hO0] using hwall)
  have hol : Block old j ⊆ O j i :=
    (block_mono_length (by have := hp i; omega)).trans
      (hosub.trans (trace_mono O hstep (by omega) hjR i))
  have hne : Block new j ⊆ O j i := (block_mono_length (by omega)).trans hnsub
  have hnocross : wall ∉ Block new (r i+j) := fun hh ↦
    Set.disjoint_left.mp ((hval j hjR).separate i b hib) (hnsub hh) hw
  have hnew := block_either_side hnocross
  have hcap (a : ℕ) (ha : Block a j ⊆ O j i) : a+j ≤ C := by
    have hlast : a+j-1 ∈ Block a j := ⟨by omega, by omega⟩
    have hbounds := (hval j hjR).pool i _ (ha hlast)
    omega
  cases left
  · have hOldRight : wall < old := by simpa [fitsSide] using hoside
    have hNewLeft := hnew.resolve_right (by simpa [fitsSide] using hnside)
    exact ⟨i,b,wall,new,old,j,O j,hib,hw,hne,hol,by omega,hOldRight,hcap old hol,hjpos,hjR,hO j hjR⟩
  · have hOldLeft : old+r i+(j-1) ≤ wall := by simpa [fitsSide, Nat.add_assoc] using hoside
    have hNewRight := hnew.resolve_left (by simpa [fitsSide] using hnside)
    exact ⟨i,b,wall,old,new,j,O j,hib,hw,hol,hne,by have := hp i; omega,hNewRight,hcap new hne,hjpos,hjR,hO j hjR⟩

private def lower (r : Demands) (i : Client) (offset : ℕ) : Demands :=
  Function.update r i (r i - offset)

private theorem lower_bump (r : Demands) (i k : Client) {offset : ℕ} (ho : offset ≤ r i) :
    lower (bump r k) i offset = bump (lower r i offset) k := by
  funext q
  by_cases hqi : q = i
  · subst q
    by_cases hik : i = k
    · subst k
      simp [lower, bump]
      omega
    · simp [lower, bump, hik]
  · by_cases hqk : q = k
    · subst k
      simp [lower, bump, hqi]
    · simp [lower, bump, hqi, hqk]

private theorem lower_grow (r : Demands) (i : Client) (j : ℕ) : lower (grow r i j) i j = r := by
  funext k
  by_cases hk : k=i
  · subst k; simp [lower, grow]
  · simp [lower, grow, hk]

private def project (f : ℕ → ℕ) (D : Set ℕ) (S : Ownership) : Ownership :=
  fun i ↦ f '' (S i \ D)

private theorem project_mono (f : ℕ → ℕ) (D : Set ℕ) {S U : Ownership} (h : ∀ i, S i ⊆ U i) :
    ∀ i, project f D S i ⊆ project f D U i := by
  intro i
  apply Set.image_mono
  intro x hx
  exact ⟨h i hx.1, hx.2⟩

private theorem projected_block_bound {C a n : ℕ} (h : Block a n ⊆ Set.Iio C) (hn : 0 < n) : a+n≤C := by
  have hl : a+n-1 ∈ Block a n := ⟨by omega, by omega⟩
  have hb : a+n-1<C := h hl
  omega

/-- The two pieces of removed space already belong to client `i`.
The persistent cell `wall` prevents any of that client's witnesses from
meeting both pieces, so the required length may be lowered uniformly. -/
private theorem transfer_winning {C C' R offset wall : ℕ} {i b : Client} {D : Set ℕ} {f : ℕ→ℕ}
    (hib : i≠b)
    (hbound : ∀ x, x<C → x∉D → f x<C')
    (hinj : Set.InjOn f (Set.Iio C \ D))
    (hshrink : ∀ a n, a+n≤C → wall∉Block a n →
      ∃ a', Block a' (n-offset) ⊆ f '' (Block a n \ D))
    (hkeep : ∀ a n, a+n≤C → Disjoint (Block a n) D →
      ∃ a', Block a' n ⊆ f '' (Block a n \ D))
    {r : Demands} {S : Ownership} (hw : Winning C R r S)
    (hoff : offset ≤ r i) (hcuts : D ⊆ S i) (hwall : wall ∈ S b) :
    Winning C' R (lower r i offset) (project f D S) := by
  have valid_map (r : Demands) (S : Ownership) (hv : ValidGrid C r S)
      (hcuts : D ⊆ S i) (hwall : wall ∈ S b) :
      ValidGrid C' (lower r i offset) (project f D S) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro k y ⟨x, ⟨hxS,hxD⟩, rfl⟩
      exact hbound x (hv.pool k x hxS) hxD
    · intro k l hkl
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, ⟨hxS,hxD⟩,rfl⟩ ⟨y, ⟨hyS,hyD⟩,hy⟩
      have he := hinj (show x∈Set.Iio C \ D from ⟨hv.pool k x hxS,hxD⟩)
        (show y∈Set.Iio C \ D from ⟨hv.pool l y hyS,hyD⟩) hy.symm
      subst y
      exact Set.disjoint_left.mp (hv.separate k l hkl) hxS hyS
    · intro k
      by_cases h0 : lower r i offset k = 0
      · refine ⟨0,by omega,?_⟩
        rw [h0]
        intro x hx
        exact False.elim (Nat.not_lt_of_ge hx.1 hx.2)
      obtain ⟨a,hcap,ha⟩ := hv.witness k
      have sim (a' : ℕ) (ha' : Block a' (lower r i offset k) ⊆ f '' (Block a (r k) \ D)) :
          a'+lower r i offset k ≤ C' ∧ Block a' (lower r i offset k) ⊆ project f D S k := by
        constructor
        · apply projected_block_bound _ (Nat.pos_of_ne_zero h0)
          intro x hx
          obtain ⟨y,⟨hy,hyD⟩,rfl⟩ := ha' hx
          exact hbound y (hv.pool k y (ha hy)) hyD
        · exact ha'.trans (Set.image_mono (fun x hx ↦ ⟨ha hx.1,hx.2⟩))
      by_cases hki : k=i
      · subst k
        have hwall' : wall ∉ Block a (r i) := fun hx ↦
          Set.disjoint_left.mp (hv.separate i b hib) (ha hx) hwall
        obtain ⟨a',ha'⟩ := hshrink a (r i) hcap hwall'
        exact ⟨a', sim a' (by simpa [lower] using ha')⟩
      · have hds : Disjoint (Block a (r k)) D := Set.disjoint_left.mpr fun x hx hD ↦
          Set.disjoint_left.mp (hv.separate k i hki) (ha hx) (hcuts hD)
        obtain ⟨a',ha'⟩ := hkeep a (r k) hcap hds
        exact ⟨a', sim a' (by simpa [lower,hki] using ha')⟩
  induction R generalizing r S with
  | zero => exact valid_map r S hw.valid hcuts hwall
  | succ R ih =>
    refine ⟨valid_map r S hw.valid hcuts hwall, ?_⟩
    intro k
    obtain ⟨U,hSU,hU⟩ := hw.2 k
    have hoU : offset ≤ bump r k i := by
      by_cases hik : i=k
      · subst k; simp [bump]; omega
      · simpa [bump,hik] using hoff
    refine ⟨project f D U,project_mono f D hSU,?_⟩
    rw [← lower_bump r i k hoff]
    exact ih hU hoU (hcuts.trans (hSU i)) (hSU b hwall)

private theorem winning_capacity_of_geometry
    (geometry : ∀ C lo hi size wall : ℕ, 0 < size → lo+size ≤ wall → wall < hi → hi+size ≤ C →
      ∃ f : ℕ→ℕ,
        let D := Block lo size ∪ Block hi size
        (∀ x, x<C → x∉D → f x<C-2*size) ∧
        Set.InjOn f (Set.Iio C \ D) ∧
        (∀ a n, a+n≤C → wall∉Block a n → ∃ a', Block a' (n-size) ⊆ f '' (Block a n \ D)) ∧
        (∀ a n, a+n≤C → Disjoint (Block a n) D → ∃ a', Block a' n ⊆ f '' (Block a n \ D)))
    {C R : ℕ} {r : Demands} {S : Ownership} (hw : Winning C R r S) (hp : ∀ i, 0 < r i) :
    (∑ i, r i)+2*R ≤ C := by
  induction R using Nat.strong_induction_on generalizing C r S with
  | _ R ih =>
    by_contra! hc
    obtain ⟨i,b,wall,lo,hi,j,U,hib,hwall,hlo,hhi,hloW,hWhi,hhiC,hj,hjR,hU⟩ :=
      forced_split hw hp hc
    obtain ⟨f,hbound,hinj,hshrink,hkeep⟩ := geometry C lo hi j wall hj hloW hWhi hhiC
    have hD : Block lo j ∪ Block hi j ⊆ U i := Set.union_subset hlo hhi
    have hj' : j ≤ grow r i j i := by simp [grow]
    have hred := transfer_winning hib hbound hinj hshrink hkeep hU hj' hD hwall
    rw [lower_grow] at hred
    have himpossible := ih (R-j) (by omega) hred hp
    have hroom : 2*j ≤ C := by omega
    omega

/-- Three clients with positive initial requests require two extra cells for each
possible further unit of demand. Prior grants may have arbitrary shapes. -/
theorem winning_capacity {C R : ℕ} {r : Demands} {S : Ownership}
    (h : Winning C R r S) (hp : ∀ i, 0 < r i) : (∑ i, r i)+2*R ≤ C := by
  apply winning_capacity_of_geometry _ h hp
  intro C lo hi j wall hj hlo hhi hcap
  let D := Block lo j ∪ Block hi j
  have hab : lo+j ≤ hi := by omega
  have rem (T : Set ℕ) : T \ D = T ∩ Compression.Remaining lo hi j := by
    ext x
    change (x∈T ∧ ¬((lo ≤ x ∧ x < lo+j) ∨ (hi ≤ x ∧ x < hi+j))) ↔
      x∈T ∧ (x < lo ∨ lo+j ≤ x) ∧ (x < hi ∨ hi+j ≤ x)
    by_cases hx : x∈T <;> simp only [hx, true_and, false_and] <;> omega
  refine ⟨Compression.contractTwo lo hi j, ?_, ?_, ?_, ?_⟩
  · intro x hx hd
    have hx' : x ∈ Compression.Block 0 C \ D := ⟨⟨Nat.zero_le _, by simpa using hx⟩, hd⟩
    rw [rem] at hx'
    have hy := Set.mem_image_of_mem (Compression.contractTwo lo hi j) hx'
    rw [Compression.contractTwo_capacity hab hcap] at hy
    simpa only [Nat.zero_add] using hy.2
  · intro x hx y hy hh
    exact Compression.contractTwo_injective_on hab
      (show x ∈ (Set.Iio C : Set ℕ) ∩ Compression.Remaining lo hi j from (rem _ ▸ hx)).2
      (show y ∈ (Set.Iio C : Set ℕ) ∩ Compression.Remaining lo hi j from (rem _ ▸ hy)).2 hh
  · intro s n _ hw
    refine ⟨Compression.contractTwo lo hi j s, ?_⟩
    change Block _ (n-j) ⊆ Compression.contractTwo lo hi j '' (Block s n \ D)
    rw [rem]
    change Compression.Block _ (n-j) ⊆ Compression.contractTwo lo hi j '' (Compression.Block s n ∩ _)
    rw [Compression.contractTwo_block_image hab]
    exact block_mono_length (Compression.contractTwo_length_wall hlo hhi hw)
  · intro s n _ hd
    refine ⟨Compression.contractTwo lo hi j s, ?_⟩
    change Block _ n ⊆ Compression.contractTwo lo hi j '' (Block s n \ D)
    rw [rem]
    change Compression.Block _ n ⊆ Compression.contractTwo lo hi j '' (Compression.Block s n ∩ _)
    rw [Compression.contractTwo_block_image hab, Compression.contractTwo_length_exact hj hab
      (hd.mono_right Set.subset_union_left) (hd.mono_right Set.subset_union_right)]

end ResourceHierarchy.Flat
