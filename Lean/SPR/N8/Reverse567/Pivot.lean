import SPR.N8.Reverse567.Pay

/-!
# Geometry forced by U(u) > 1
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

theorem upperU (hu : 1 < B.U B.u) :
    (B.s - B.ξ) * (B.i - B.c) < (B.i - B.s) * (B.c - B.r) := by
  have hc := B.cs.trans B.su
  rw [U,one_lt_div (mul_pos (sub_pos.mpr hc) (sub_pos.mpr B.ξu))] at hu
  have h₁ : (B.s-B.ξ)*(B.u-B.c) < (B.u-B.s)*(B.c-B.r) := by linarith only [hu]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hc).le
  have h₂ := mul_pos (mul_pos (sub_pos.mpr B.cs) (sub_pos.mpr B.ui)) (sub_pos.mpr B.rc)
  linarith only [h₂,mul_lt_mul_of_pos_right h₁ (sub_pos.mpr B.ci)]

theorem upperF (hu : 1 < B.U B.u) : B.s - B.ξ < B.c - B.r := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.ci).le
  linarith only [upperU hu,mul_pos (sub_pos.mpr B.rc) (sub_pos.mpr B.cs)]

theorem lowerC (hu : 1 < B.U B.u) (hl : B.c - B.r < B.s - B.c) :
    B.c < B.ξ := by
  linarith only [upperF hu,hl]

theorem lastPart (hu : 1 < B.U B.u) :
    (B.s - B.b) / (B.i - B.b) * (B.i / B.π) < (B.c - B.r) / (B.ξ - B.r) := by
  have h₁ : (B.s-B.b)/(B.i-B.b) < (B.c-B.r)/(B.i-B.r) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr B.bi) (sub_pos.mpr B.ri)]
    linarith only [upperU hu,mul_pos (sub_pos.mpr B.ξb) (sub_pos.mpr B.ci)]
  have hr := B.ra.trans B.aξ
  have h₂ : B.i/B.π < (B.i-B.r)/(B.ξ-B.r) := by
    rw [div_lt_div_iff₀ B.πp (sub_pos.mpr hr)]
    linarith only [mul_pos B.rp (sub_pos.mpr B.πi),mul_pos B.ip (sub_pos.mpr B.ξπ)]
  have h₃ := mul_lt_mul_of_pos h₁ h₂
    (div_pos (sub_pos.mpr B.bs) (sub_pos.mpr B.bi))
    (div_pos (sub_pos.mpr B.ri) (sub_pos.mpr hr))
  rwa [div_mul_div_cancel₀ (sub_pos.mpr B.ri).ne'] at h₃

theorem rootPart (hu : 1 < B.U B.u) :
    (B.Y - B.π) / (B.Y - B.s) < (B.ξ - B.r) / (B.s - B.c) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr B.sY) (sub_pos.mpr B.cs)]
  have hf := sub_pos.mpr (upperF hu)
  linarith only [upperU hu,mul_pos hf (sub_pos.mpr B.iY),
    mul_pos (sub_pos.mpr B.ξπ) (sub_pos.mpr B.cs)]

theorem middlePart (hu : 1 < B.U B.u) (hl : B.c - B.r < B.s - B.c) :
    (B.b - B.a) / (B.b - B.c) < (B.s - B.a - (B.c - B.r)) / (B.s - B.c - (B.c - B.r)) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr B.cb) (sub_pos.mpr hl)]
  have h₁ : B.s-(B.c-B.r) < B.b := by linarith only [upperF hu,B.ξb]
  linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr B.ac)]

end Frame

end
end SPR.N8.Reverse567
