import SPR.N9.PeakPrice.AtUnit

/-!
# Charge the actual weak fourth root to the second true odd root

All dimensional factors are retained until the final division. The
leading coefficients enter through the gain at zero of the even block.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem band_price (ht : lifted M) :
    ψ M (z M) * (c M-R M) * (z M+e M-R M) <
      (s M-c M) * ψ M (b M) * V M (b M) * (P M-R M) := by
  have hz := ψ_pos M (zl M)
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have hr : 0 < P M - R M := sub_pos.mpr (E M).rs
  have he : 0 < z M + e M - R M := by
    linarith only [show 0 < z M from (E M).ip,R_e M]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [mul_lt_mul_of_pos_right (unit_price M ht) hr,
    mul_pos (mul_pos hz he) (mul_pos (sub_pos.mpr (bR M)) (sub_pos.mpr (cP M)))]

theorem early_price (ht : lifted M) :
    (h M-z M)*(K M-z M)*(c M-R M)*(z M+e M-R M)*(l M-b M) <
      (s M-c M)*(h M-b M)*V M 0*K M*(P M-R M)*(l M-z M) := by
  have hh := sub_pos.mpr ((bz M).trans ((zl M).trans (lh M)))
  have hz := sub_pos.mpr (zl M)
  have hs := sub_pos.mpr ((cu M).trans (us M))
  have hr : 0 < P M - R M := sub_pos.mpr (E M).rs
  have hb := sub_pos.mpr ((bz M).trans (zl M))
  have h₁ := band_price M ht
  unfold ψ at h₁
  field_simp at h₁
  have h₂ := tilt M (b_pos M) ((bz M).trans (E M).ik)
  linarith only [h₁,mul_lt_mul_of_pos_right h₂ (mul_pos (mul_pos hs hh) (mul_pos hr hz))]

theorem spend_price (ht : lifted M) :
    (h M-z M)*(K M-z M)*(c M-R M)*(z M+P M)*(l M-b M) <
      (z M-c M)*(h M-b M)*K M*(P M-R M)*(l M-z M) := by
  have hz : 0 < z M := (E M).ip
  have h₁ := sub_pos.mpr ((zl M).trans (lh M))
  have h₂ : 0 < K M-z M := sub_pos.mpr (E M).ik
  have h₃ := sub_pos.mpr (R_c M)
  have h₄ := sub_pos.mpr ((bz M).trans (zl M))
  have hp := P_pos M
  have he := (R_pos M).trans (R_e M)
  have hr : 0 < P M - R M := sub_pos.mpr (E M).rs
  have hh := sub_pos.mpr ((bz M).trans ((zl M).trans (lh M)))
  have hk := mul_pos (mul_pos hh (E M).kp) (mul_pos hr (sub_pos.mpr (zl M)))
  have hs := sub_pos.mpr ((cu M).trans (us M))
  have h₅ : e M * (z M+P M) < (z M+e M-R M)*(R M+P M) := by
    linarith only [mul_pos hz (sub_pos.mpr (eP M)),
      mul_pos (R_pos M) (add_pos (sub_pos.mpr (Pz M)) (sub_pos.mpr (R_e M)))]
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [mul_lt_mul_of_pos_right (early_price M ht) (add_pos (R_pos M) hp),
    mul_lt_mul_of_pos_left h₅ (mul_pos (mul_pos h₁ h₂) (mul_pos h₃ h₄)),
    mul_lt_mul_of_pos_right (top_cap M) (mul_pos hs hk),
    mul_lt_mul_of_pos_right (low_charge_cap M ht) hk]

end SPR.N9.PeakPrice
end
