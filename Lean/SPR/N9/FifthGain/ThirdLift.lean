import SPR.N9.FifthGain.ThirdRow
import SPR.N9.FifthGain.RiseGeometry

/-!
# The third price against the actual fifth reading

For the rising branch, convexity bounds ψ at each earlier argument,
even when the first argument is zero and the endpoint values agree.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem below_fee (ht : lifted M) {t : ℝ} (ha : a M ≤ t) (hf : t < f M) :
    ψ M t < commonFee M t := by
  have hl := hf.trans (fl M)
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr (fl M)
  have h₃ : (l M - t) * (l M - f M) ≤ highResidue M :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) h₂.le).trans ht
  have hm : ψ M t ≤ ψ M (f M) := by
    rw [ψ_eval M hl,ψ_eval M (fl M)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₃ (sub_pos.mpr hf).le]
  have hs := hm.trans_lt
    (lt_mul_of_one_lt_left (ψ_pos M (fl M)) (rising M (implies_rise M ht)).1)
  exact hs.trans ((after M).trans (common_decreasing M hf le_rfl).2)

theorem third_lift (ht : lifted M) : bill M (u M) < paid M (u M) * V M (u M) := by
  have ha := (ab M).trans ((bc M).trans (cu M))
  have hf := (up M).trans (gf M)
  have hp := mul_lt_mul_of_pos_right (below_fee M ht ha.le hf) (bill_pos M)
  rw [third_value] at hp
  apply lt_of_mul_lt_mul_left _ (ψ_pos M (ul M)).le
  exact hp.trans_eq (by ac_rfl)

theorem third_short (ht : lifted M) :
    (u M - c M) * (z M - u M) < (s M - u M) * (u M - R M) * V M (u M) := by
  have hp := sub_pos.mpr (Pu M)
  have hu := u_pos M
  have hm := gain_pos M (uK M)
  have hc := sub_pos.mpr (cu M)
  have hs := sub_pos.mpr (us M)
  have h₀ : 0 < r M := M.wp 1 (by decide) (by decide)
  have h₁ := mul_lt_mul_of_pos_left
    (mul_lt_mul (sub_lt_sub_left (eP M) (u M)) (sub_le_sub_right (ig M).le _)
      (sub_pos.mpr (uz M)) (sub_pos.mpr (eu M)).le)
    (mul_pos hu hc)
  have h₂ := mul_lt_mul_of_pos_right (sub_lt_self (u M) h₀)
    (mul_pos (mul_pos hs (sub_pos.mpr (Ru M))) (mul_pos hp hm))
  have he := third_lift M ht
  unfold bill paid at he
  apply lt_of_mul_lt_mul_left _ (mul_pos hu hp).le
  linarith only [h₁,he,h₂]

theorem third_c (ht : lifted M) :
    z M * (u M - c M) < c M * (u M - R M) * V M (u M) := by
  have hz : 0 < z M := (E M).ip
  have h₀ := sub_pos.mpr ((cP M).trans (E M).si)
  have h₁ : z M * (s M - u M) < c M * (z M - u M) := by
    linarith only [gap_low M ht,mul_pos h₀ (sub_pos.mpr (Pu M))]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (uz M)).le
  linarith only [mul_lt_mul_of_pos_left (third_short M ht) hz,
    mul_lt_mul_of_pos_right h₁ (mul_pos (sub_pos.mpr (Ru M)) (gain_pos M (uK M)))]

end SPR.N9.FifthGain
end
