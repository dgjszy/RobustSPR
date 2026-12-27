import SPR.N9.NearAngle.Marks

/-!
# Use the two endpoint signs for both interior comparisons
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open SPR.N8.Tail33

def leftZ (s : ℝ) := V.γ - V.v - V.target s V.v
def leftX (s : ℝ) := V.γ - 1 - V.target s 1

theorem vp' : V.v < V.p := V.v1.trans (V.oneY.trans V.yp)
theorem vq : V.v < V.q := V.v1.trans V.q1
theorem vh : V.v < V.h := V.v1.trans V.oneH
theorem p1 : 1 < V.p := V.oneY.trans V.yp
theorem yq : V.y < V.q := V.yp.trans V.pq
theorem nq : V.n < V.q := V.np'.trans V.pq

namespace Raised
variable {V : View} {s : ℝ} (H : V.Raised s)
include H

theorem compare {t : ℝ} (hv : V.v < t) (hp : t < V.p) (hh : V.h ≠ t) :
    (V.h - t) * (V.γ - t - V.target s t) / ((V.p - t) * (V.q - t)) <
      (V.h - V.v) * V.leftZ s / ((V.p - V.v) * (V.q - V.v)) := by
  unfold leftZ
  rw [← H.cancel hh (V.vp.trans hv) (hp.trans V.pl),
    ← H.cancel V.vh.ne' V.vp (V.v1.trans V.oneL)]
  apply Dividend.compare _ _ _ _ _ hv hp V.pq H.new_pole H.new_gain
    (V.d1.trans (V.q1.trans H.new_pole)) (V.jp.trans (V.pq.trans H.new_pole))
  · rw [H.cancel V.hP.ne V.pp V.pl]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr V.hP) (sub_pos.mpr H.before)
  · rw [H.cancel V.hQ.ne V.qp V.ql]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr V.hQ) (sub_neg.mpr H.after)

theorem first :
    (V.h - 1) * V.leftX s * ((V.p - V.v) * (V.q - V.v)) <
      (V.h - V.v) * V.leftZ s * ((V.p - 1) * (V.q - 1)) := by
  exact (div_lt_div_iff₀ (mul_pos (sub_pos.mpr V.p1) (sub_pos.mpr V.q1))
    (mul_pos (sub_pos.mpr V.vp') (sub_pos.mpr V.vq))).mp
      (H.compare V.v1 V.p1 V.oneH.ne')

theorem second :
    (V.y - V.h) * ((V.y - V.γ + V.target s V.y) / (V.p - V.y)) * ((V.p - V.v) * (V.q - V.v)) <
      (V.h - V.v) * V.leftZ s * (V.q - V.y) := by
  have he := (div_lt_div_iff₀ (mul_pos (sub_pos.mpr V.yp) (sub_pos.mpr V.yq))
    (mul_pos (sub_pos.mpr V.vp') (sub_pos.mpr V.vq))).mp
      (H.compare (V.v1.trans V.oneY) V.yp V.hy.ne)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr V.yp)]
  linarith only [he]

end Raised

end SPR.N9.FreeRate.View
end
