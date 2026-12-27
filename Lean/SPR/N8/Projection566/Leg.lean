import SPR.N8.Projection566.Room
import SPR.N8.Projection566.Cancel

/-!
# An adjustable lower price without square roots
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def Ratio (R : ℝ) := (R - P.X) / (P.V - P.X)
def height (R : ℝ) := P.alpha * ((P.I - P.X) / (R - P.X))
def length (R : ℝ) := 1 - P.X / R

theorem αp : 0 < P.alpha := mul_pos (div_pos P.Hp P.Mp) P.Fp

theorem hpos {R : ℝ} (hr : P.V ≤ R) : 0 < P.height R :=
  mul_pos P.αp (div_pos (sub_pos.mpr P.XI) (sub_pos.mpr (P.XV.trans_le hr)))

theorem jdiff {R : ℝ} (hr : P.V ≤ R) : P.t ≤ P.length R := by
  exact sub_le_sub_left (div_le_div_of_nonneg_left P.Xp.le P.Vp hr) _

theorem jone {R : ℝ} (hr : P.V ≤ R) : P.length R < 1 :=
  sub_lt_self _ (div_pos P.Xp (P.Vp.trans_le hr))

theorem motion {R : ℝ} (hr : P.V ≤ R) :
    (P.Ratio R - 1) * (1 - P.length R) = P.length R / P.t - 1 := by
  have hv := sub_pos.mpr P.XV
  have hw := P.Vp.trans_le hr
  have hp := P.Vp
  rw [Ratio, length, t, show 1 - P.X / P.V = (P.V - P.X) / P.V by field_simp]
  field_simp
  ring

theorem split_price {R : ℝ} (hr : P.V ≤ R) :
    P.height R * P.Z * P.Ratio R = P.first * ((P.I - P.X) / (P.V - P.X)) := by
  have h := sub_pos.mpr (P.XV.trans_le hr)
  unfold height first Ratio
  field_simp

theorem ratio_one_le {R : ℝ} (hr : P.V ≤ R) : 1 ≤ P.Ratio R :=
  (one_le_div (sub_pos.mpr P.XV)).mpr (sub_le_sub_right hr _)

/-- The price is affine in an arbitrary supporting coefficient w.
The lower value j need not exclude zero. -/
theorem support {R a j w : ℝ} (hr : P.V ≤ R)
    (ha : a ≤ P.height R * P.Z) (hj : j ≤ P.length R)
    (hw : 0 ≤ w) (hc : w * (1 - j) ≤ a) :
    a + w * (j / P.t - 1) ≤ P.first * ((P.I - P.X) / (P.V - P.X)) := by
  have hv := P.ratio_one_le hr
  have h₁ := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (div_le_div_of_nonneg_right hj P.tp.le) 1) hw
  rw [← P.motion hr] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hj 1) hw).trans hc
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hv)
  rw [← P.split_price hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hv))
  linarith only [h₁, h₃]

end Profile

end
end SPR.N8.Projection566
