import SPR.N8.Head12.Distance
import SPR.N8.Head12.Ratio

/-!
# Both charges pay for the same third reading
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem charge_conversion {z : ℝ} (hz : 0 < z) (hd : z ≤ R.d) :
    (R.k + z) / (R.k - R.e) * ((R.n - R.e) / (R.n + R.d)) < R.M * R.charge z := by
  have hk := H.kp
  have hh := H.hp
  have hv := add_pos hk hz
  have h₁ := sub_pos.mpr H.ek'
  have h₂ := sub_pos.mpr H.en
  have h₃ := H.nd
  have h₄ := add_pos hh hz
  refine lt_trans ?_ (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right H.lower (div_pos hv hk)) (div_pos hh h₄)) H.Mp)
  have ha := (mul_le_mul_of_nonneg_left (add_le_add_right hd R.h) (sq_nonneg (R.n - R.e))).trans_lt
    H.conversion
  field_simp
  linarith only [ha]

theorem ell_k : R.ell < R.ω * ((R.k + R.d) / (R.k - R.e)) * ((R.n - R.e) / (R.n + R.d)) := by
  refine H.ell_ω.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left ?_ H.ωp) (div_pos (sub_pos.mpr H.en) H.nd))
  rw [div_lt_div_iff₀ (sub_pos.mpr H.eY) (sub_pos.mpr H.ek')]
  linarith only [mul_pos (sub_pos.mpr H.kY) (add_pos H.dp H.ep)]

theorem ell_Ps : R.ell < R.ω * R.M * R.Ps := by
  have h := (H.charge_conversion H.dp le_rfl).trans (mul_lt_mul_of_pos_left H.Ps_gt H.Mp)
  rw [mul_assoc]
  exact H.ell_k.trans (by rw [mul_assoc];exact mul_lt_mul_of_pos_left h H.ωp)

theorem f_shift : R.f * (R.k + R.d) < R.k + (R.d - R.q) := by
  have ht := add_pos one_pos H.tp
  unfold Frame.f
  field_simp
  have h := mul_lt_mul_of_pos_left H.ek H.qp
  unfold Frame.t
  linarith only [h]

theorem ell_Pa : R.f * R.ell < R.ω * R.M * R.Pa := by
  have h := (H.charge_conversion (sub_pos.mpr H.qd) (sub_le_self _ H.qp.le)).trans
    (mul_lt_mul_of_pos_left H.Pa_gt H.Mp)
  have hf := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right H.f_shift (sub_pos.mpr H.ek'))
    (div_pos (sub_pos.mpr H.en) H.nd)
  refine (mul_lt_mul_of_pos_left H.ell_k H.fp).trans ?_
  exact lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_left (hf.trans h) H.ωp).trans_eq (by ring))

end Valid

end
end SPR.N8.Head12
