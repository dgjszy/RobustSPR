import SPR.N8.Angle33.AtPi

/-!
# The late gain between any two early reference points
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

omit H in
theorem late_pair {a b s t : ℝ} (hst : s < t) (hta : t < a) (hab : a < b) :
    (b - s) / (a - s) < (b - t) / (a - t) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hst.trans hta)) (sub_pos.mpr hta)]
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hst)]

omit H in
theorem W_parts (t : ℝ) : B.W t = (B.Y - t)*
    (((B.h - t) / (B.d - t)) * ((B.l - t) / (B.j - t)) * ((B.O - t) / (B.N - t))) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  unfold Frame.W
  ring

theorem W_step {s t : ℝ} (hst : s < t) (ht : t ≤ B.i) :
    B.W s * (B.Y - t) < B.W t * (B.Y - s) := by
  have hs := hst.trans_le ht
  have h₁ := late_pair hst (ht.trans_lt H.id') H.dh
  have h₂ := late_pair hst (ht.trans_lt H.ij) H.jl
  have h₃ := late_pair hst (ht.trans_lt H.iN) H.NO
  have h₄ := mul_lt_mul_of_pos h₁ h₂
    (div_pos (sub_pos.mpr (hs.trans H.ih)) (sub_pos.mpr (hs.trans H.id')))
    (div_pos (sub_pos.mpr (ht.trans_lt H.il)) (sub_pos.mpr (ht.trans_lt H.ij)))
  have h₅ := mul_lt_mul_of_pos h₄ h₃
    (mul_pos (div_pos (sub_pos.mpr (hs.trans H.ih)) (sub_pos.mpr (hs.trans H.id')))
      (div_pos (sub_pos.mpr (hs.trans H.il)) (sub_pos.mpr (hs.trans H.ij))))
    (div_pos (sub_pos.mpr (ht.trans_lt H.iO)) (sub_pos.mpr (ht.trans_lt H.iN)))
  rw [W_parts, W_parts (B := B) t]
  linarith only [mul_lt_mul_of_pos_left h₅
    (mul_pos (sub_pos.mpr (ht.trans_lt H.iY)) (sub_pos.mpr (hs.trans H.iY)))]

theorem G_step {s t : ℝ} (hst : s < t) (ht : t ≤ B.i) :
    B.G / B.W t * (B.Y - t) < B.G / B.W s * (B.Y - s) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ (H.W_pos ht) (H.W_pos (hst.le.trans ht))]
  linarith only [mul_lt_mul_of_pos_left (H.W_step hst ht) H.Gp]

end Valid

end
end SPR.N8.Data33
