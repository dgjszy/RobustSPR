import SPR.N9.Across45.Slope

/-!
# A single unmatched weak pole in the upper estimate
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem at_v :
    Real.log (L.H₁.eval t) - Real.log (L.H.eval t) <
      step L.v t L.ξ + step L.v t L.d - step L.v t L.k - step L.v t L.h +
        step L.v t L.β - step L.v t L.i := by
  have h := I.loss
  rw [factor_growth (L.ok.w_order true).injective (L.ok.deg true) (L.ok.w_zero true)
        (L.early₂.sign true).ne I.teval.ne',
      factor_growth (L.ok.z_order true true).injective (L.ok.edge true true)
        (L.ok.root true true) upper_v.ne' I.one.ne',
      factor_growth (L.ok.w_order false).injective (L.ok.deg false) (L.ok.w_zero false)
        (L.early₂.sign false).ne I.peval.ne',
      factor_growth (L.ok.z_order false false).injective (L.ok.edge false false)
        (L.ok.root false false) val_v.ne' I.feval.ne] at h
  simp only [Fin.sum_univ_four] at h
  let s := step L.v t
  change _ ≤ s 0 + (s L.c+s L.d+s L.j+s L.z) + (s L.ξ+s L.β+s L.N+s L.O) -
    (s L.r+s L.s+s L.h+s L.l) - (s L.f+s L.i+s L.k+s L.n) at h
  unfold s at h
  have hrs := L.rc.trans (L.ca.trans (L.ab.trans L.bs))
  have hsv := L.su.trans L.uv
  have hjl := L.jm.trans (L.mp.trans L.pl)
  linarith only [h,step_left I.vt L.fpos (L.fu.trans L.uv),
    step_left I.vt (L.ca.trans (L.ab.trans L.bs)) hsv,
    step_pos I.vt (hrs.trans hsv),step_right I.vt I.tj hjl,
    step_right I.vt I.tN (L.Nδ.trans L.δn),
    step_neg I.vt (I.tl.trans L.lz),step_neg I.vt (I.tn.trans L.nO)]
end Inside

end
end SPR.N9.Across45.Layout
