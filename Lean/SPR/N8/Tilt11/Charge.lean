import SPR.N8.Tilt11.Difference

/-!
# The charge on the even sum gap for a reversed pair
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem coeff_i {t : ℝ} (hn : R.n ≤ t) :
    D.coeff t < (R.i * (R.q + t - D.c) - t * R.q) / (t * (t - D.c)) := by
  have hc := sub_pos.mpr (D.cn.trans_le hn)
  apply div_lt_div_of_pos_right _ (mul_pos (D.H.np.trans_le hn) hc)
  exact sub_lt_sub_right (mul_lt_mul_of_pos_right D.wi (by linarith only [hc, D.H.qp])) _

theorem coeff_le {t : ℝ} (hn : R.n ≤ t) :
    D.coeff t < (R.i - D.c) / (t - D.c) := by
  have hi := D.gap_pos.trans_le hn
  have ht := D.H.np.trans_le hn
  have hc := sub_pos.mpr (D.cn.trans_le hn)
  refine (D.coeff_i hn).trans ?_
  field_simp
  linarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr D.cq)]

theorem coeff_quarter {t : ℝ} (hn : R.n ≤ t) (hq : t < R.q) :
    4 * D.coeff t * (t - R.i) < R.q - D.c := by
  have hi := D.gap_pos.trans_le hn
  have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (D.coeff_le hn)
    (by norm_num : (0:ℝ) < 4)) (sub_pos.mpr hi)
  refine ht.trans_le (le_trans ?_ (sub_lt_sub_right hq D.c).le)
  have hc := sub_pos.mpr (D.cn.trans_le hn)
  field_simp
  linarith only [sq_nonneg (t - R.i - (R.i - D.c))]

theorem charge : ∃ t, R.n ≤ t ∧ t < R.q ∧
    R.B * (R.q - D.c) < D.M * D.coeff t * (t - R.i) := by
  obtain ⟨t, hn, hq, he⟩ := D.reversed
  have h := D.slope_pay hn hq he
  have hc := sub_pos.mpr D.cq
  have hp := D.H.qp
  rw [D.slope_eq hn hq] at h
  field_simp at h
  exact ⟨t, hn, hq, by linarith only [h]⟩

theorem B_small : 4 * R.B < D.M := by
  obtain ⟨t, hn, hq, he⟩ := D.charge
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr D.cq).le
  linarith only [he, mul_lt_mul_of_pos_left (D.coeff_quarter hn hq) D.mp]

end Tilt

end
end SPR.N8.Tail33
