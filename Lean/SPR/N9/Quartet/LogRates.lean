import SPR.N9.Quartet.RealWidth

/-!
# Relative slopes of the main coefficients and the second quadratic
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)


open SPR.N8.Fourth (Rate)

theorem factor_rate {t : ℝ} (ht : 0 < t) (hl : t < L.l) :
    Rate t I.factor (I.slope t) := by
  have hw := hl.trans L.lw
  have hu := hw.trans I.wW
  have hg := add_pos ht I.gp
  have hh := divide ((down hw).square.mul (add_const hg))
    (((down hu).square.mul (unit ht)).mul (down hl))
    (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hu)) ht) (sub_pos.mpr hl))
  have h₁ : 1 / (t + I.g) - 1 / t = -(I.g / (t * (t + I.g))) := by field_simp; ring
  convert! hh using 1
  unfold slope debt
  linarith only [h₁]

theorem b_rate : Rate L.p I.b (I.e - I.q) := by
  simpa only [zero_add,sub_eq_add_neg] using!
    ((Rate.constant (1 + L.W.coeff 4)).mul (rise I.Ωp)).mul (down I.pZ)

theorem upper_rate : 2 * I.slope L.p ≤ 1 / (L.l - L.p) + I.slope L.p := by
  unfold slope
  linarith only [I.debt_pos L.pp L.pw]

theorem main {t a : ℝ} (ht : 0 < t) (hl : t < L.l) (hg : HasDerivAt I.gamma a t) :
    HasDerivAt I.G (I.G t * I.slope t + I.factor t * a) t := by
  have hd := I.factor_rate ht hl
  unfold Rate at hd
  convert! hd.mul hg using 1
  unfold G
  ring

end Plot

end
end SPR.N9.Quartet

