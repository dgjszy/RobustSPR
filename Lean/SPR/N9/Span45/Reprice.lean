import SPR.N9.Span45.Full

/-!
# Charge the true distance to the upper odd root in the whole open interval
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

open Real
namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem full_price :
    log L.fee + log (L.H₁.eval t) - log (L.H.eval t) + log (L.h-t) +
        log (t-L.k) + log (L.p-L.v) + log (L.d-L.u) + log (L.v-L.ξ) + log (t-L.β) <
      log (L.h-L.v) + log (t-L.d) + log (L.p-L.u) + log (L.k-L.u) +
        log (t-L.ξ) + log (t-L.β) := by
  have h := I.at_v
  have k := L.fee_budget
  have u := step_neg L.uv L.vz
  simp only [gain,step,changeLog] at h k u
  have hi := log_lt_log (sub_pos.mpr L.ui) (sub_lt_sub_right L.iβ L.u)
  have ht := log_lt_log (sub_pos.mpr (L.βv.trans I.vt)) (sub_lt_sub_left L.iβ t)
  simp only [show L.v-L.p = -(L.p-L.v) by ring,show L.u-L.p = -(L.p-L.u) by ring,
    show L.u-L.β = -(L.β-L.u) by ring,show L.u-L.i = -(L.i-L.u) by ring,
    show L.v-L.k = -(L.k-L.v) by ring,show L.u-L.k = -(L.k-L.u) by ring,
    show L.v-L.d = -(L.d-L.v) by ring,show L.u-L.d = -(L.d-L.u) by ring,
    show L.v-L.h = -(L.h-L.v) by ring,show t-L.h = -(L.h-t) by ring,log_neg_eq_log] at h k
  linarith only [h,k,u,hi,ht]
end Inside

end
end SPR.N9.Across45.Layout
