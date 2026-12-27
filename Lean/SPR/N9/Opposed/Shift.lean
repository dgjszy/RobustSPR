import SPR.N9.Opposed.Stretch

/-!
# Quantitative information from the same early product at the other zero
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


theorem initial (hc : (1 - h.t) * (1 + h.J) * ((1 + h.n) * (1 + h.b)) ≤ 1) :
    (1-h.A)*(1+h.n) < 1 := by
  have hl := sub_pos.mpr (h.lT.trans (h.TA.trans h.one))
  have hb := add_pos one_pos h.bp
  have hn := add_pos one_pos h.np
  have ha := sub_pos.mpr h.one
  have hw := add_pos one_pos h.wp
  have hs : (1-h.T)*(1-h.C) < (1-h.l)*(1-h.A) :=
    mul_lt_mul (sub_lt_sub_left h.lT _) (sub_le_sub_left h.AC.le _)
      (sub_pos.mpr h.Ct) hl.le
  have hj : (1 - h.t) * (1 + h.J) * ((1 + h.n) * (1 + h.b)) ≤ 1 := by
    exact hc
  have hm : (1+h.K)*(1+h.Z) < (1+h.n)*(1+h.b) :=
    h.fee.trans (mul_lt_mul_of_pos_left (add_lt_add_right h.pb _) hn)
  have hp := mul_lt_mul hs hm.le (mul_pos (add_pos one_pos h.Rp)
    (add_pos one_pos h.zp)) (mul_pos hl ha).le
  have hg := mul_lt_mul hp (add_le_add_right h.kb.le _) (add_pos one_pos h.kp)
    (mul_pos (mul_pos hl ha) (mul_pos hn hb)).le
  have hh : ((1-h.A)*(1+h.n)*(1+h.b))^2*(1-h.l) <
      (1-h.l)*(1-h.A)*((1+h.n)*(1+h.b))*(1+h.b) := by
    have hy := h.equal
    rw [mul_pow _ (1+h.W),mul_right_comm _ ((1+h.W)^2) _,
      mul_right_comm _ (1+h.k) (1+h.Z)] at hy
    have hx := mul_le_mul_of_nonneg_left hj
      (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (h.TA.trans h.one)) (sub_pos.mpr h.Ct))
        (add_pos one_pos h.Rp)) (add_pos one_pos h.zp)) (add_pos one_pos h.kp)).le
    have hr := le_mul_of_one_le_right
      (mul_nonneg (sq_nonneg ((1-h.A)*(1+h.n)*(1+h.b))) hl.le)
      (show 1 ≤ (1+h.W)^2 by linarith only [sq_nonneg h.W,h.wp])
    linarith only [hg,hx,hy,hr]
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (mul_pos hl ha) hn)
    (sq_pos_of_pos hb)).le
  linarith only [hh]

theorem strict_A (hc : (1 - h.t) * (1 + h.J) * ((1 + h.n) * (1 + h.b)) ≤ 1) : 4/5 < h.A := by
  linarith only [h.initial hc,mul_pos (sub_pos.mpr h.one) (sub_pos.mpr h.strong)]

theorem strict_p : 4/5 < h.p := by
  by_contra! hn
  linarith only [h.low,hn,h.strong,mul_le_mul_of_nonneg_left hn h.np.le]

end Window

end
end SPR.N9.Opposed

