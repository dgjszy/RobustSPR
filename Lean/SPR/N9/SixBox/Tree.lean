import SPR.N9.SixBox.Cell

/-!
# Exhaustive finite check without any external table
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Cell

variable (b : Cell)
def cut : Cell × Cell :=
  let X := 2 * (b.y - b.x)
  let A := b.c - b.a
  let T := b.T - b.t
  let B := b.R - b.l
  if max (max A T) X ≤ B then
    let i := (b.l + b.R) / 2
    ({b with R := i}, {b with l := i})
  else if max A X ≤ T then
    let i := (b.t + b.T) / 2
    ({b with T := i}, {b with t := i})
  else if X ≤ A then
    let i := (b.a + b.c) / 2
    ({b with c := i}, {b with a := i})
  else
    let i := (b.x + b.y) / 2
    ({b with y := i}, {b with x := i})

/-- Two contractions before bisecting. Both children include the midpoint. -/
def scan : Nat → Cell → Bool
  | 0, c => c.empty
  | n+1, c =>
    let e := c.step
    if e.empty then true
    else
      let f := e.step
      if f.empty then true
      else scan n f.cut.1 && scan n f.cut.2

end Cell

end
end SPR.N9.SixBox
