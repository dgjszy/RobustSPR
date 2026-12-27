import SPR.N9.BodyTangent.Margin
import SPR.N9.Earlier.Chord
import SPR.N8.Third.Tangent

/-!
# A one - sided Taylor estimate for the actual ordinary width

The coefficient bound comes from the chord on the fourth power.
No power below four needs a strictly positive coefficient.
-/
namespace SPR.N9.BodyTangent
noncomputable section
open Polynomial SPR.N8

def mean (W : ℝ[X]) (v : ℝ) := v * Middle.slope W v
def gap (u v : ℝ) := (v - u) / v

variable {W : ℝ[X]} {u v : ℝ}

theorem bounds (hw : Middle.Width W) (hu : 0 < u) (hv : u < v) :
    0 ≤ mean W v ∧ 0 ≤ W.eval u / W.eval v ∧ 1 - mean W v * gap u v ≤ W.eval u / W.eval v ∧
      W.eval u / W.eval v ≤ 1 ∧
      W.eval u / W.eval v ≤ 1 - mean W v * gap u v + 3 / 2 * mean W v * gap u v ^ 2 := by
  have hp := hu.trans hv
  have hh := hw.pos v hp
  have hs := hw.slope_nonneg hp
  have hd : 0 ≤ W.derivative.eval v := by
    rwa [Middle.slope, le_div_iff₀ hh, zero_mul] at hs
  refine ⟨mul_nonneg hp.le hs, div_nonneg (hw.pos u hu).le hh.le,?_,
    (div_le_one hh).mpr (hw.mono hu.le hv.le),?_⟩
  · unfold mean Middle.slope gap
    field_simp
    linarith only [Third.width_tangent hw hp hu]
  have h₁ := Earlier.chord hw.coeff hw.degree hu hv
  have h₂ : Earlier.loss u v ≤ 6 * v ^ 2 := by
    unfold Earlier.loss
    linarith only [mul_le_mul_of_nonneg_right hv.le hp.le,
      pow_le_pow_left₀ hu.le hv.le 2]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg (v - u)) hd)
  have hm : 2 * v * (W.eval u - W.eval v + (v - u) * W.derivative.eval v) ≤
      3 * (v - u) ^ 2 * W.derivative.eval v := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [h₁, h₃]
  unfold mean Middle.slope gap
  field_simp
  linarith only [hm]

end
end SPR.N9.BodyTangent
