import SPR.N9.Across45.Change

/-!
# The common chord cancels the two closest true roots
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

open Real

theorem priced :
    log (L.H₁.eval t) - log (L.H.eval t) + log (L.h-t) +
        log (t-L.k) + log (L.p-L.v) + log (L.d-L.u) + log (L.v-L.ξ) + log (t-L.v) <
      log (L.h-L.v) + log (t-L.d) + log (L.p-L.u) + log (L.k-L.u) +
        log (t-L.ξ) + log (t-L.β) := by
  have h := I.at_v
  have k := L.budget_inner
  have u := step_neg L.uv L.vz
  simp only [gain,step,changeLog] at h k u
  have ht : log (L.i-L.u) + log (t-L.v) < log (L.β-L.u) + log (t-L.i) := by
    -- This display is checked directly from the order at the two ends.
    rw [← log_mul (sub_pos.mpr L.ui).ne' (sub_pos.mpr I.vt).ne',
        ← log_mul (sub_pos.mpr (L.ui.trans L.iβ)).ne'
          (sub_pos.mpr ((L.iβ.trans L.βv).trans I.vt)).ne']
    apply log_lt_log (mul_pos (sub_pos.mpr L.ui) (sub_pos.mpr I.vt))
    linarith only [mul_pos (sub_pos.mpr L.iβ) (sub_pos.mpr ((L.iβ.trans L.βv).trans I.vt)),
      mul_pos (sub_pos.mpr L.ui) (sub_pos.mpr (L.iβ.trans L.βv))]
  simp only [show L.v-L.p = -(L.p-L.v) by ring,show L.u-L.p = -(L.p-L.u) by ring,
    show L.u-L.β = -(L.β-L.u) by ring,show L.u-L.i = -(L.i-L.u) by ring,
    show L.u-L.d = -(L.d-L.u) by ring,show L.u-L.k = -(L.k-L.u) by ring,
    show L.v-L.h = -(L.h-L.v) by ring,show t-L.h = -(L.h-t) by ring,log_neg_eq_log] at h k
  linarith only [h,k,u,ht]
end Inside

end
end SPR.N9.Across45.Layout
