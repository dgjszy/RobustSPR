import SPR.N9.EarlyFour.Line
import SPR.N9.Ratio115.Physical

/-!
# Keeping both early root ratios in the fifth - contact budget

The product of the two ratios replaces the previous single ratio.
Two strictly positive terms are retained when eliminating the mass.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open EarlyFour

variable (D : Frame)

def doubleWindow := D.window * D.latePenalty

def surplusFour (v : ℝ) :=
  cover D.c D.η D.τ * D.due v / D.earlySquare D.τ +
  EarlyFour.reserve D.a D.b D.c D.η D.τ v D.entryA D.entry

theorem double_pos : 0 < D.doubleWindow := mul_pos D.window_pos D.penalty_pos

theorem enlarged : D.window < D.doubleWindow := by
  apply lt_mul_of_one_lt_right D.window_pos
  exact one_lt_mul_of_lt_of_le
    ((one_lt_div (sub_pos.mpr D.τa)).mpr (sub_lt_sub_right D.aρ _))
    ((one_lt_div (sub_pos.mpr D.τb)).mpr (sub_lt_sub_right D.bc _)).le

theorem square_pos : 0 < D.earlySquare D.τ :=
  mul_pos (pow_pos (sub_pos.mpr D.τa) 2) (pow_pos (sub_pos.mpr D.τb) 2)

theorem mass_double :
    D.mass * D.doubleWindow * D.earlySquare D.τ = D.earlyFour D.τ := by
  have h₁ := sub_pos.mpr D.τa
  have h₂ := sub_pos.mpr D.τb
  have h₃ := sub_pos.mpr D.τc
  have h₄ := sub_pos.mpr D.τη
  unfold doubleWindow window latePenalty mass earlySquare earlyFour value
  field_simp
  ring

theorem double_read (v : ℝ) :
    (D.mass * D.doubleWindow + D.surplusFour v) * D.earlySquare D.τ =
      D.debitFour v D.τ := by
  unfold surplusFour
  rw [add_mul,D.mass_double,add_mul,div_mul_cancel₀ _ D.square_pos.ne',← add_assoc]
  unfold debitFour offer due
  rw [mul_comm (EarlyFour.reserve _ _ _ _ _ _ _ _)]

namespace Live
variable {D} (h : D.Live)
include h

theorem positive_surplus {v : ℝ} (hv : D.c < v) : 0 < D.surplusFour v := by
  have h₁ := D.αp.trans D.ατ
  have h₂ := D.τc.trans hv
  have h₃ := D.bc.trans hv
  have hh := h.actual_prices
  have hc : 0 < D.due v := add_pos (hh.1.trans hh.2)
    (mul_pos (mul_pos (div_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.ab'))
      (div_pos (sub_pos.mpr h₃) (sub_pos.mpr h₂))) (sub_pos.mpr hh.2))
  have he : 0 < cover D.c D.η D.τ :=
    mul_pos (mul_pos h₁ (sub_pos.mpr D.τc)) (sub_pos.mpr D.τη)
  exact add_pos (div_pos (mul_pos he hc) D.square_pos)
    (div_pos (mul_pos (mul_pos (mul_pos (h₁.trans h₂) (sub_pos.mpr hv))
      (sub_pos.mpr (D.ηb.trans h₃))) (sub_pos.mpr hh.2)) (mul_pos (mul_pos (mul_pos
      (sub_pos.mpr h₂) (sub_pos.mpr (D.ab'.trans h₃))) (sub_pos.mpr h₃)) (sub_pos.mpr D.ab')))

theorem double_charge {v : ℝ} (hv : D.c < v) (hd : v < D.d) :
    D.mass * D.doubleWindow + D.surplusFour v < 1 := by
  apply lt_of_mul_lt_mul_right _ D.square_pos.le
  rw [D.double_read,one_mul]
  exact h.earlier hv hd D.τa

end Live
end
end SPR.N9.Twelve.Frame
