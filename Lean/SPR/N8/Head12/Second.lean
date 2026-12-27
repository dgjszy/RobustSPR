import SPR.N8.Head12.Cap

/-!
# The second price with and without the last two factors
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem ρ1 : R.ρ < 1 := by
  have h := H.sum
  unfold Frame.i at h
  linarith only [h, H.dt, H.tπ]

theorem Rq_bound : (R.π - R.q) * R.Rq < R.i - R.q - R.ρ := by
  have ha := sub_pos.mpr H.qρ
  have hb := add_pos (sub_pos.mpr H.qπ) ha
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [mul_lt_mul_of_pos_left H.farq (sub_pos.mpr H.qπ),
    mul_pos ha (sub_pos.mpr H.sum)]

theorem far_bound :
    (R.ρ - R.q) * ((R.π - R.q) * R.Rq) < (R.d - R.q) * (1 - R.q) := by
  refine (mul_lt_mul_of_pos_left H.Rq_bound (sub_pos.mpr H.qρ)).trans ?_
  unfold Frame.i
  linarith only [mul_pos (sub_pos.mpr H.ρd) (sub_pos.mpr H.ρ1)]

theorem second :
    R.charge (R.d - R.q) * (R.c - R.q) * (R.d - R.q) <
      (1 - R.u) * (R.S - R.q) * ((R.ρ - R.q) * ((R.π - R.q) * R.Rq)) := by
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_right H.sS R.q)
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr H.rq) (sub_pos.mpr H.qρ))
      (sub_pos.mpr H.qπ)) H.Rqp)
  apply lt_of_mul_lt_mul_right _ H.qp.le
  rw [mul_right_comm ((1 - R.u) * (R.S - R.q)) _ R.q, mul_right_comm (1 - R.u) _ R.q,
    sub_mul, one_mul, H.u_eq]
  linarith only [H.atQ, h]

theorem Pa_gt : R.charge (R.d - R.q) < R.Pa := by
  rw [Frame.Pa, lt_div_iff₀ (sub_pos.mpr H.qc)]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.qd).le
  refine H.second.trans ?_
  exact (mul_lt_mul_of_pos_left H.far_bound
    (mul_pos H.u1' (sub_pos.mpr H.qS))).trans_eq (by ring)

theorem pPa : R.p < R.Pa := (H.charge_gt (sub_pos.mpr H.qd)).trans H.Pa_gt

theorem second_raw : R.p * (R.c - R.q) < (1 - R.u) * (R.S - R.q) * ((R.π - R.q) * R.Rq) := by
  have h := mul_lt_mul_of_pos_right (H.charge_gt (sub_pos.mpr H.qd)) (sub_pos.mpr H.qc)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.qd).le
  refine (mul_lt_mul_of_pos_right h (sub_pos.mpr H.qd)).trans (H.second.trans ?_)
  have hp := mul_pos (mul_pos H.u1' (sub_pos.mpr H.qS)) (mul_pos (sub_pos.mpr H.qπ) H.Rqp)
  linarith only [mul_pos hp (sub_pos.mpr H.ρd)]

end Valid

end
end SPR.N8.Head12
