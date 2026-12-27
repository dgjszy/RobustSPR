import SPR.N9.Slant.Allocation
import SPR.N9.Slant.Stationary
import SPR.N9.Slant.Spectra
import SPR.N9.Slant.Exclude

/-!
# A common five-contact slope bound for the genuine Laurent width
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


include F

/-- Both signs of the original endpoint are allowed.
The actual quartic is normalized once at v, including its constant term. -/
theorem short (hq : B.L.m ^ 2 ≤ B.L.p) : B.j < 2 * B.y := by
  by_contra! hj
  let R : Record :=
    ⟨F.h,F.t,F.n,F.x,F.w,F.k,F.K,F.β,F.i,F.hp,F.h1,F.tp,F.t1,F.wp,F.wk,F.kx,
      F.xn,F.nK,F.floor,F.second,F.third,F.sum,F.first hj hq,F.last hq⟩
  exact R.impossible (F.cap hj)

end Axis

end
end SPR.N9.Slant

