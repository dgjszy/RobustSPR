import SPR.N8.Head12.Order

/-!
# The common upper location of the second weak even root
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem g_eq : R.g * (R.i - R.r) = R.c - R.r := div_mul_cancel₀ _ (sub_pos.mpr H.ri).ne'
theorem u_eq : R.u * R.q = R.r := div_mul_cancel₀ _ H.qp.ne'

theorem sS : R.s < R.S := by
  unfold Frame.S
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.ri).le
  have h : R.i - R.t = 1 - R.e := by unfold Frame.i Frame.t; ring
  rw [add_mul, mul_assoc _ R.g, H.g_eq, ← h]
  linarith only [H.cap]

theorem Si : R.S < R.i := by
  have h := mul_lt_of_lt_one_right H.e1' H.g1
  unfold Frame.S Frame.t Frame.i
  linarith only [h]

theorem bS : R.b < R.S := H.bs.trans H.sS
theorem tS : R.t < R.S := H.tb.trans H.bS
theorem qS : R.q < R.S := H.qs.trans H.sS
theorem rS : R.r < R.S := H.rq.trans H.qS
theorem Sp : 0 < R.S := H.rp.trans H.rS

theorem Ps_pos : 0 < R.Ps :=
  div_pos (mul_pos (mul_pos H.rp H.ip) H.Sp) (mul_pos H.dp H.cp)
theorem Pa_pos : 0 < R.Pa :=
  div_pos (mul_pos (mul_pos H.u1' H.q1') (sub_pos.mpr H.qS)) (sub_pos.mpr H.qc)
theorem ell_pos : 0 < R.ell :=
  mul_pos (div_pos H.Sp (mul_pos H.gp (sub_pos.mpr H.rS)))
    (div_pos (sub_pos.mpr H.cπ) (sub_pos.mpr H.ρπ))

theorem charge_gt {z : ℝ} (hz : 0 < z) : R.p < R.charge z := by
  rw [Frame.charge, mul_assoc]
  apply lt_mul_of_one_lt_right H.pp
  rw [div_mul_div_comm, one_lt_div (mul_pos H.kp (add_pos H.hp hz))]
  linarith only [mul_pos (sub_pos.mpr H.kh) hz]

theorem Ps_gt : R.charge R.d < R.Ps := by
  rw [Frame.Ps, lt_div_iff₀ (mul_pos H.dp H.cp), mul_comm R.d R.c]
  exact H.atZ.trans (by linarith only [mul_lt_mul_of_pos_left H.sS (mul_pos H.rp H.ip)])

theorem pPs : R.p < R.Ps := (H.charge_gt H.dp).trans H.Ps_gt

end Valid

end
end SPR.N8.Head12
