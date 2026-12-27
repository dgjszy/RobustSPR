import SPR.N9.Quartet.Product

/-!
# Cancellation of the four front factors without dividing by the corner
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Roots

variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

def front (t : ℝ) := I.a t * (t - R.f) * (t - R.g)

theorem front_pos {t : ℝ} (hl : L.u ≤ t) (hr : t < I.W) : 0 < R.front t :=
  mul_pos (mul_pos (I.apos (I.βu.trans_le hl) hr) (sub_pos.mpr (R.fu.trans_le hl)))
    (sub_pos.mpr (R.gu.trans_le hl))

theorem factor {t : ℝ} (hl : L.u ≤ t) (hr : t < I.W) : R.front t * R.F t = I.Y t := by
  have hb := sub_pos.mpr (I.βu.trans_le hl)
  have hw := sub_pos.mpr hr
  have hf := sub_pos.mpr (R.fu.trans_le hl)
  have hg := sub_pos.mpr (R.gu.trans_le hl)
  unfold front Plot.a F Chord.front Chord.endPair Plot.Y Frame.core
  field_simp
  rw [sub_neg_eq_add]
  ring

theorem product (t : ℝ) :
    I.a t * P.R t = R.front t * (P.k * ((R.a - t) * (R.b - t))) := by
  rw [R.eq,front,←neg_sub R.a t,←neg_sub R.b t]
  ring

theorem contact {t : ℝ} (hl : L.u ≤ t) (hr : t ≤ L.v)
    (hz : I.a t * P.R t + I.b t * I.Y t = 0) :
    (1 + L.W.coeff 4) * (I.Ω - t) * (R.F t * (I.Z - t)) = P.k * (R.a - t) * (R.b - t) := by
  have hw := hr.trans_lt (L.vp.trans I.pW)
  rw [R.product,←R.factor hl hw,Plot.b] at hz
  apply mul_left_cancel₀ (R.front_pos hl hw).ne'
  linear_combination -hz

def price := P.k * (R.a - L.v) / ((1 + L.W.coeff 4) * (I.Ω - L.v))

theorem price_pos : 0 < R.price :=
  div_pos (mul_pos R.kp (sub_pos.mpr R.va))
    (mul_pos Plot.ζp (sub_pos.mpr I.vΩ))

theorem price_le : P.k ≤ (1 + L.W.coeff 4) * R.price := by
  have h := sub_pos.mpr I.vΩ
  have hp : 0 < 1 + L.W.coeff 4 := Plot.ζp
  unfold price
  field_simp
  linarith only [mul_nonneg R.kp.le (sub_nonneg.mpr R.oa)]

end Roots

end
end SPR.N9.Quartet

