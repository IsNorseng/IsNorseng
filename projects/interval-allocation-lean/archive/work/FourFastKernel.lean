import Std

/-!
# A finite reserve game for depth four

Each of four groups has two clients. The reserve consists of four half-unit
cells. A group crossing one half and a client crossing one quarter or one
half must receive a contiguous block. A client always receives a fresh block.
-/

namespace HierarchyFourBandGame

def group (v : Nat) := if v < 4 then v else (v - 4) / 2

/-- Two-bit flags give threshold counts in quarter units. -/
def flag (f v : Nat) := (f >>> (2*v)) &&& 3

def groupWeight (f p : Nat) :=
  max (flag f p) (flag f (4+2*p) + flag f (5+2*p))

def legalWeight (f : Nat) : Bool :=
  groupWeight f 0 + groupWeight f 1 + groupWeight f 2 + groupWeight f 3 < 4

/-- Four four-bit labels store zero (free) or one plus the deepest owner. -/
def owner (g x : Nat) := (g >>> (4*x)) &&& 15

def usable (v label : Nat) : Bool :=
  label == 0 || (if v < 4 then group (label-1) == v else label == group v + 1)

def give (g v x : Nat) :=
  let old := owner g x
  if old == 0 || 4 ≤ v then g - (old <<< (4*x)) + ((v+1) <<< (4*x)) else g

def next (f v : Nat) :=
  f + ((if v < 4 then 2 else 1) <<< (2*v))

def canRaise (f v : Nat) : Bool := flag f v < 2 && legalWeight (next f v)

def wins : Nat → Nat → Nat → Bool
  | 0, f, _ => (List.range 12).all fun v => !(canRaise f v)
  | n+1, f, g => (List.range 12).all fun v =>
      if !canRaise f v then true else
        let f' := next f v
        let len := flag f' v
        (List.range (5-len)).any fun x =>
          usable v (owner g x) && (len == 1 || usable v (owner g (x+1))) &&
          wins n f' (if len == 1 then give g v x else give (give g v x) v (x+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_cells_suffice : wins 4 0 0 = true := by decide

end HierarchyFourBandGame
