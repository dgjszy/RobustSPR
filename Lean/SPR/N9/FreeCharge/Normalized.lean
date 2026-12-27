import SPR.N9.ChordCost.Endpoint

/-!
# The price divided by the two residual distances
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 SPR.N9.Chord12
variable (D : Frame)

def normalized (t : ℝ) :=
  first D.α t * ((D.γ-t)/(D.m-t)) * ((D.ν-t)/(D.m-t)) *
    ((D.δ-t)/(D.n-t)) * (D.j-t)

theorem late_eq {t : ℝ} (ht : t < D.m) :
    D.late t = (D.m-t)*D.normalized t := by
  have hm := sub_pos.mpr ht
  have hn := sub_pos.mpr (ht.trans D.mn)
  unfold normalized late price
  field_simp

theorem normalized_pos {t : ℝ} (ht : D.α < t) (hg : t < D.γ) (hm : t < D.m) :
    0 < D.normalized t :=
  pos_of_mul_pos_right ((D.late_eq hm).symm.trans_gt (D.sign_price ht hg hm)) (sub_pos.mpr hm).le

namespace Live
variable {D} (h : D.Live)
include h

theorem ratio_bound :
    D.L.val D.x * D.normalized D.τ < D.L.val D.τ * D.normalized D.x := by
  have hx := D.xz.trans D.zm
  have ht := D.τx.trans hx
  have ha := h.high_first
  have hb := h.low_middle
  rw [test,D.late_eq ht,mul_left_comm] at ha
  rw [test,D.late_eq hx,mul_left_comm D.unitCost] at hb
  replace ha := (mul_lt_mul_iff_right₀ (sub_pos.mpr ht)).mp ha
  replace hb := (mul_lt_mul_iff_right₀ (sub_pos.mpr hx)).mp hb
  have h₁ := D.normalized_pos D.ατ (D.τx.trans D.xγ) ht
  have h₂ := D.normalized_pos (D.ατ.trans D.τx) D.xγ hx
  linarith only [mul_lt_mul_of_pos_right ha h₂,mul_lt_mul_of_pos_right hb h₁]
end Live

end
end SPR.N9.Twelve.Frame
