import SPR.N8.Slope.Small
import SPR.N8.Slope.Nonreal
import SPR.N8.TailPeak.Distances
import SPR.N8.TailPeak.FromData

/-!
# The residual has two distinct negative roots under the last two contacts
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

open TailPeak

include F

/-- The case of a coincident residual pair is also excluded. -/
theorem negative (h : Late B) : B.L.p < B.L.m ^ 2 ∧ B.L.m < 0 := by
  have hq : B.L.p < B.L.m^2 := by
    by_contra! hq
    have hl := F.small hq
    have hm : -B.y ≤ B.L.m := by
      by_contra! he
      nlinarith only [hq,hl,mul_pos (sub_pos.mpr he)
        (show 0 < B.y-B.L.m by linarith only [he,B.ypos])]
    have hj : 2*B.y < B.j :=
      (((frameOf B h.hit h.jm).estimates h.chord hl.le).2 hm).1
    exact hj.asymm (F.short hq)
  refine ⟨hq,?_⟩
  by_contra! hm
  have ha := B.L.nn hm
  unfold Twin.Pair.val Twin.quad at ha
  linarith only [ha,hq]

end Axis

end
end SPR.N8.Slope
