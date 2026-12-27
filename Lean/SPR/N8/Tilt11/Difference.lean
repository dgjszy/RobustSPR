import SPR.N8.Tilt11.Frame

/-!
# Upper and lower estimates for the divided difference of the early factor
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem slope_eq {t : ℝ} (hn : R.n ≤ t) (hq : t < R.q) :
    D.slope t = D.M / (R.q * (R.q - D.c)) * D.coeff t := by
  have ht := D.H.np.trans_le hn
  have hp := D.H.qp
  have hc := sub_pos.mpr (D.cn.trans_le hn)
  have hd := sub_pos.mpr D.cq
  have he := sub_pos.mpr hq
  rw [slope, D.early R.q (D.vn.trans D.H.nq).le, D.early t (D.vn.le.trans hn), coeff]
  field_simp
  ring

theorem f_payment {t : ℝ} (hn : R.n ≤ t) (hq : t < R.q) :
    R.B * (R.q - t) < (R.f t - R.f R.q) * (t - R.i) * (R.q - R.A) := by
  have ht := D.H.An.trans_le hn
  have ha := sub_pos.mpr ht
  have hb := sub_pos.mpr D.H.Aq
  have hf := sub_pos.mpr (D.H.f_antitone ht hq)
  have h₁ := add_pos_of_pos_of_nonneg (D.H.np.trans_le hn) D.H.τp
  have h₂ := div_lt_div_of_pos_left D.H.Tp h₁ (add_lt_add_left hq R.τ)
  refine lt_trans ?_ (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_left D.H.iA t) hf) hb)
  have he (u : ℝ) (hu : R.A < u) :
      (R.f u - 1) * (u - R.A) = R.A - R.i + R.B + R.T / (u + R.τ) := by
    rw [Frame.f, add_sub_cancel_left, div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
  linarith only [mul_pos (sub_pos.mpr D.H.iA) (sub_pos.mpr hq),
    mul_pos (div_pos D.H.Tp h₁) (sub_pos.mpr hq),
    mul_lt_mul_of_pos_right h₂ ha, congrArg (·*(R.q - R.A)) (he t ht),
    congrArg (·*(t - R.A)) (he R.q D.H.Aq)]

theorem slope_pay {t : ℝ} (hn : R.n ≤ t) (hq : t < R.q)
    (he : R.U t * R.f t < R.U R.q * R.f R.q) :
    R.B < D.slope t * R.q * (t - R.i) := by
  have ht := D.H.An.trans_le hn
  have hf := sub_pos.mpr (D.H.f_antitone ht hq)
  have hi := sub_pos.mpr (D.gap_pos.trans_le hn)
  have ha : R.f t - R.f R.q < (R.U R.q - R.U t) * R.f R.q := by
    linarith only [he, mul_pos (sub_pos.mpr (D.high (D.vn.le.trans hn))) hf]
  have hu := pos_of_mul_pos_left (hf.trans ha) D.H.fq.le
  have hv : (R.f t - R.f R.q) * (R.q - R.A) < (R.U R.q - R.U t) * R.q := by
    have h := mul_lt_mul_of_pos_right ha (sub_pos.mpr D.H.Aq)
    linarith only [h, mul_lt_mul_of_pos_left D.scaled_angle hu]
  rw [slope, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr hq)]
  linarith only [D.f_payment hn hq, mul_lt_mul_of_pos_right hv hi]

end Tilt

end
end SPR.N8.Tail33
