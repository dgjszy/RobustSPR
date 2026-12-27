import SPR.N9.Across45.BillAt

/-!
# Pay the interior window from the ordinary odd coefficients
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem lower : L.H.eval t + L.H₁.eval L.d < L.H₁.eval t := by
  have h := L.ok.width_mono true (L.vpos.trans L.vd) I.dt.le
  have h' := L.ok.second true false (L.ηu.trans (L.uv.trans L.vd)) (L.dx.trans L.xB)
  simp only [Normal.Data.W,eval_sub] at h
  unfold H H₁
  linarith only [h,h']

theorem last_pair :
    L.H₁.eval t * (L.d-L.ξ)*(L.d-L.β) <
      L.H₁.eval L.d * (t-L.ξ)*(t-L.β) := by
  have h := mul_lt_mul' (sub_lt_sub_left I.dt L.N).le (sub_lt_sub_left I.dt L.O)
    (sub_pos.mpr (I.tN.trans (L.Nδ.trans (L.δn.trans L.nO)))).le (sub_pos.mpr (I.dt.trans I.tN))
  have he := L.ξu.trans (L.uv.trans L.vd)
  have hb := L.βv.trans L.vd
  have hp := mul_lt_mul_of_pos_left h (mul_pos (L.ok.top true true)
    (mul_pos (mul_pos (sub_pos.mpr he) (sub_pos.mpr hb))
      (mul_pos (sub_pos.mpr (he.trans I.dt)) (sub_pos.mpr (hb.trans I.dt)))))
  rw [L.ok.edge_eval true true,L.ok.edge_eval true true]
  unfold ξ β N O at *
  linear_combination hp

theorem odd :
    L.H.eval t * (t-L.ξ) * (t-L.β) <
      L.H₁.eval t * (t-L.d) * (t+L.d-L.ξ-L.β) := by
  have he := sub_pos.mpr ((L.ξu.trans L.uv).trans I.vt)
  have hb := sub_pos.mpr (L.βv.trans I.vt)
  linarith only [I.last_pair,mul_lt_mul_of_pos_right I.lower (mul_pos he hb)]
end Inside

end
end SPR.N9.Across45.Layout
