import SPR.N8.Horizontal.Leaf

/-!
# The interior reading with a fourth weak odd root
-/

namespace SPR.N9.Roof

noncomputable section

open SPR.N8 SPR.N8.Horizontal Certificate.Grid Horizontal.Test

/-- The average of z and η w pays for the extra last pole. -/
def midpoint (b : Cell) :=
  let p := 1-1/(1+(b 2).hi/(b 3).lo)
  let q := 1-1/(1+((b 2).hi/(b 3).lo+zh b))
  let r := 1/(2+(b 2).lo/sh b)
  let u := 1/(2+(b 2).hi/sl b)
  let v := 1-far b
  let num := q*(1-(b 0).lo*v)*(1-(b 1).lo*v)
  let e := ((b 1).hi*(b 3).hi+zh b)/2
  let d := 2*q*(1-(1-q)*(1-e))*(2+p*(1+oh b))
  let lhs := ((1-r)*(1-loss b*r))^2
  let rhs := num^2*(1-u)+d
  decide (0 < lhs.d * rhs.d) && decide (rhs.n * lhs.d < lhs.n * rhs.d)

/-- All labels other than the single interior test keep their octic meanings. -/
def gate (i : ℕ) (b : Cell) : Bool :=
  if i = 8 then valid b && midpoint b else ok i b

end
end SPR.N9.Roof

