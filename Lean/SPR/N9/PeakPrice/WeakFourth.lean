import SPR.N9.PeakPrice.PaidUnit
import SPR.N9.PeakPrice.Corrected

/-!
# The low pole and the true high price constrain the fourth weak root

The estimate uses only dimensionless ratios. It includes the actual
early contact in the denominator of the ratio involving L.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

def budget := (z M-c M)*(P M-R M)/(z M*(c M-R M))
def fourth := (z M-b M)/(l M-b M)

theorem budget_pos : 0 < budget M := by
  have hc := sub_pos.mpr ((cP M).trans (Pz M))
  exact div_pos (mul_pos hc (sub_pos.mpr (E M).rs))
    (mul_pos (E M).ip (sub_pos.mpr (R_c M)))

theorem budget_cap (ht : lifted M) : budget M < 2 := by
  rw [budget,div_lt_iff₀ (mul_pos (E M).ip (sub_pos.mpr (R_c M)))]
  rw [← mul_assoc]
  exact half_price M ht

theorem fourth_bill (ht : lifted M) :
    (1-z M/I M)^2 * (1+P M/z M) < budget M * (1-fourth M) := by
  have hz : 0 < z M := (E M).ip
  have hi : 0 < I M := (H M).ip
  have hk : 0 < K M := (E M).kp
  have h₁ := sub_pos.mpr (zI M)
  have h₂ := sub_pos.mpr ((bz M).trans ((zl M).trans (lh M)))
  have hb := sub_pos.mpr ((bz M).trans (zl M))
  have hc := sub_pos.mpr (R_c M)
  have h₃ : (I M-z M)*(h M-b M) < I M*(h M-z M) := by
    have hh : I M < h M := Secant.hw M
    linarith only [mul_pos hz (sub_pos.mpr hh),mul_pos (b_pos M) h₁]
  have h₄ : (I M-z M)*K M < I M*(K M-z M) := by
    have hh : I M < K M := M.bands true false false false 1 2 (by decide)
    linarith only [mul_pos hz (sub_pos.mpr hh)]
  have h₅ := mul_lt_mul h₃ h₄.le (mul_pos h₁ hk)
    (mul_pos hi (sub_pos.mpr ((zl M).trans (lh M)))).le
  rw [budget,fourth,show 1 - (z M-b M)/(l M-b M) = (l M-z M)/(l M-b M) by
    rw [← div_self hb.ne',← sub_div]; ring]
  field_simp
  apply lt_of_mul_lt_mul_right _ (mul_pos h₂ hk).le
  linarith only [mul_lt_mul_of_pos_right h₅ (mul_pos (mul_pos hc hb) (add_pos hz (P_pos M))),
    mul_lt_mul_of_pos_left (spend_price M ht) (mul_pos hi hi)]

end SPR.N9.PeakPrice
end
