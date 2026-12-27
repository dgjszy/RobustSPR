import SPR.N8.Band12.Base

/-!
# Two exact weighted combinations of the price bounds
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem ps_eval : R.Ps * R.c = R.u * (R.i * R.S / R.V) := by
  have hd := H.dp
  have hq := H.qp
  have hc := H.cp
  unfold Frame.Ps Frame.u Frame.V
  field_simp

theorem pa_eval : R.Pa * (R.c - R.q) = (1 - R.u) * (1 - R.q) * (R.S - R.q) :=
  div_mul_cancel₀ _ (sub_pos.mpr H.qc).ne'

theorem weighted (a : ℝ) :
    (1 - R.u) * (a * R.c) + R.u * (a * (R.c - R.q)) = a * R.g * R.X := by
  rw [Frame.X, mul_assoc a, H.g_eq, ← H.u_eq]
  ring

theorem combined {a : ℝ} (ha : a ≤ R.p) :
    a * R.g * R.X < R.B * ((1 + 1 / R.V) * R.S - R.q * (1 - R.q)) := by
  have h₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (ha.trans_lt H.pPs) H.cp) H.u1'
  have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (ha.trans_lt H.pPa) (sub_pos.mpr H.qc)) H.up
  rw [← H.weighted]
  refine (add_lt_add h₁ h₂).trans_eq ?_
  rw [H.ps_eval, H.pa_eval, Frame.B, Frame.i, ← H.Vq]
  have hv := H.Vp
  field_simp
  ring

theorem combined_far : R.ell * R.g * R.X <
    R.ω * R.M * R.B * (R.i * R.S / R.V + (1 - R.q) * (R.S - R.q) / R.f) := by
  have h₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right H.ell_Ps H.cp) H.u1'
  have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    ((lt_div_iff₀ H.fp).mpr (by rw [mul_comm R.ell];exact H.ell_Pa)) (sub_pos.mpr H.qc)) H.up
  rw [← H.weighted]
  refine (add_lt_add h₁ h₂).trans_eq ?_
  rw [mul_assoc _ R.Ps R.c, H.ps_eval, div_mul_eq_mul_div, mul_assoc _ R.Pa, H.pa_eval, Frame.B]
  ring

theorem scale_far : R.ell * R.scale R.g < R.Φ R.g := by
  have h := (lt_div_iff₀ H.Xp).mpr H.combined_far
  rw [Frame.scale, Frame.Φ, div_mul_eq_mul_div, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h (sub_pos.mpr ((div_lt_one H.Sp).mpr H.rS))

end Valid

end
end SPR.N8.Head12
