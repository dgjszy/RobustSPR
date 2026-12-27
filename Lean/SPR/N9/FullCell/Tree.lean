import SPR.N9.FullCell.Cell

/-!
# Contractions and closed bisections for the common-slope problem
-/
namespace SPR.N9.FullCell
noncomputable section

namespace Cell

variable (r : Cell)

def cut : Cell × Cell :=
  let x := 13*(r.I-r.i)
  let y := 18*(r.B-r.b)
  let z := 14*(r.J-r.j)
  let d := 12*(r.D-r.d)
  let h := 9*(r.H-r.h)
  if max (max y z) (max d h) ≤ x then
    let i := (r.i+r.I)/2
    ({r with I := i},{r with i := i})
  else if max z (max d h) ≤ y then
    let b := (r.b+r.B)/2
    ({r with B := b},{r with b := b})
  else if max d h ≤ z then
    let j := (r.j+r.J)/2
    ({r with J := j},{r with j := j})
  else if h ≤ d then
    let u := (r.d+r.D)/2
    ({r with D := u},{r with d := u})
  else
    let v := (r.h+r.H)/2
    ({r with H := v},{r with h := v})

def next : Option Cell :=
  let p := r.order.early
  if p.empty || p.lost then none else some p.narrow

def branch : Option Cell :=
  match r.next with
  | none => none
  | some u =>
    match u.next with
    | none => none
    | some v => v.next

def scan : Nat → Cell → Bool
  | 0, c => c.empty
  | n+1, c =>
    match c.branch with
    | none => true
    | some p => scan n p.cut.1 && scan n p.cut.2
end Cell
end
end SPR.N9.FullCell
