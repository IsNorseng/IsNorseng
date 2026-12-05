import Std

/-!
# A finite certificate for the upper bound at depth four

There are four nodes at depth two and eight at depth three. Nodes 0 through 3
are the parents. Children of parent `p` have indices `4+2*p` and `5+2*p`.
Four physical cells of length 1/2 augment two units of permanent base space.
Flags of the parents are 0 and 2; flags of the children are 0, 1 and 2.
Each move raises one flag. Labels of physical cells are 0 for an empty cell
and `i+1` for the deepest owner `i`. A parent owns all its children's cells.

Checking the Boolean proposition recursively examines every legal next flag.
A positive result supplies a response for every move. The zero-fuel case
checks that the state really has no legal next flag.
-/

namespace HierarchyFourBandGame

abbrev Flags := List Nat
abbrev Grants := List Nat

def parentOf (i : Nat) : Nat := if i < 4 then i else (i-4)/2

def raised (flags : Flags) (i : Nat) : Flags :=
  flags.set i (if i < 4 then 2 else flags.getD i 0 + 1)

def weight (flags : Flags) : Nat :=
  ((List.range 4).map fun p =>
    max (flags.getD p 0) (flags.getD (4+2*p) 0 + flags.getD (5+2*p) 0)).sum

def legal (flags : Flags) (i : Nat) : Bool :=
  flags.getD i 0 < 2 && weight (raised flags i) < 4

/-- A new child block is disjoint from all earlier child blocks,
including its own. This permits fresh left/right anchors for its leaves. -/
def usable (i label : Nat) : Bool :=
  label == 0 ||
    (if i < 4 then parentOf (label-1) == i else label == parentOf i + 1)

def assign (grants : Grants) (i start length : Nat) : Grants :=
  (List.range 4).map fun x =>
    let old := grants.getD x 0
    if start ≤ x && x < start+length && (old == 0 || 4 ≤ i) then i+1 else old

def wins : Nat → Flags → Grants → Bool
  | 0, flags, _ => (List.range 12).all fun i => !(legal flags i)
  | fuel+1, flags, grants =>
      (List.range 12).all fun i =>
        if legal flags i then
          let next := raised flags i
          let length := next.getD i 0
          (List.range (5-length)).any fun start =>
            (List.range length).all (fun offset => usable i (grants.getD (start+offset) 0)) &&
              wins fuel next (assign grants i start length)
        else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_cells_suffice :
    wins 4 (List.replicate 12 0) (List.replicate 4 0) = true := by native_decide

end HierarchyFourBandGame

#print axioms HierarchyFourBandGame.four_cells_suffice
