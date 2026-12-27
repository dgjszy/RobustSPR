import SPR.N8.Tilt11.Charge

/-!
# The largest possible positive slope over the late interval
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem coeff_bare {t : ℝ} (hn : R.n ≤ t) :
    D.coeff t < (R.i * t - R.q * (t - R.i)) / t ^ 2 := by
  have ht := D.H.np.trans_le hn
  have hc := sub_pos.mpr (D.cn.trans_le hn)
  refine (D.coeff_i hn).trans ?_
  field_simp
  linarith only [mul_pos (mul_pos D.cp D.H.qp) (sub_pos.mpr (D.gap_pos.trans_le hn))]

theorem coeff_max {t : ℝ} (hn : R.n ≤ t) (hp : 0 < D.coeff t) :
    D.coeff t < D.L := by
  have ht := D.H.np.trans_le hn
  have hh := D.coeff_bare hn
  have hv : 0 < R.i * t - R.q * (t - R.i) := by
    simpa using (lt_div_iff₀ (sq_pos_of_pos ht)).mp (hp.trans hh)
  have hx : 0 < R.q * R.i * (R.n + t) - (R.q - R.i) * R.n * t := by
    linarith only [mul_pos D.H.np hv, mul_pos (mul_pos D.H.qp D.H.ip) ht]
  refine hh.trans_le ?_
  have ha := D.H.np
  unfold L
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hn) hx.le]

theorem Lp : 0 < D.L := by
  obtain ⟨t, hn, _, h⟩ := D.charge
  have ha := mul_pos D.H.Bp (sub_pos.mpr D.cq)
  have hi := sub_pos.mpr (D.gap_pos.trans_le hn)
  have hp := pos_of_mul_pos_right (pos_of_mul_pos_left (ha.trans h) hi.le) D.mp.le
  exact hp.trans (D.coeff_max hn hp)

theorem ep : 0 < D.ε := div_pos (mul_pos D.mp D.Lp) D.H.qp

theorem slope_limit {t : ℝ} (hn : R.n ≤ t) (hq : t < R.q) :
    D.slope t < D.ε / (R.q - D.c) := by
  have he : D.coeff t < D.L := by
    rcases lt_or_ge 0 (D.coeff t) with h|h
    · exact D.coeff_max hn h
    · exact h.trans_lt D.Lp
  rw [D.slope_eq hn hq, ε]
  exact (mul_lt_mul_of_pos_left he
    (div_pos D.mp (mul_pos D.H.qp (sub_pos.mpr D.cq)))).trans_eq (by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring)

theorem L_small : D.L < 1 - 2 * ((R.n - R.i) / R.n) := by
  have hn := D.H.np
  unfold L
  field_simp
  linarith only [mul_pos (sub_pos.mpr D.H.nq) (sub_pos.mpr D.gap_pos)]

theorem gap_half : 2 * (R.n - R.i) < R.n := by
  have h := D.Lp.trans D.L_small
  have hn := D.H.np
  field_simp at h
  linarith only [h]

theorem z_small : R.z + 2 * R.H < 1 := by
  unfold Frame.z Frame.H
  linarith only [D.gap_half]

end Tilt

end
end SPR.N8.Tail33
