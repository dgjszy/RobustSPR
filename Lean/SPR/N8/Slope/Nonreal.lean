import SPR.N8.Slope.Stationary
import SPR.N8.Slope.Spectra
import SPR.N8.Slope.Exclude

/-!
# Excluding simultaneous late separation and a nonpositive discriminant
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

include F

/-- The slope and the two shares are computed from the same odd cubic. -/
theorem short (hq : B.L.m ^ 2 ≤ B.L.p) : B.j < 2 * B.y := by
  by_contra! hj
  have hd : 0 ≤ delta F.h F.n F.x := F.delta_eq.symm ▸ sub_nonneg.mpr F.νβ
  let R : Record :=
    ⟨F.h,F.t,F.n,F.x,F.w,F.k,F.K,F.β,F.i,F.hp,F.h1,F.tp,F.t1,F.wp,F.wk,F.kx,
      F.xn,F.nK,hd,F.budget,F.sum,F.first hq,F.last hq⟩
  exact R.impossible (F.cap hj)

end Axis

end
end SPR.N8.Slope
