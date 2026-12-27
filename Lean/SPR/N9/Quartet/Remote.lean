import SPR.N9.Quartet.Balance

/-!
# One transfer proves both the pole separation and the strict lower bound
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Roots

variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

theorem price_eq : P.k * (R.a - L.v) = (1 + L.W.coeff 4) * (I.Ω - L.v) * R.price :=
  (mul_div_cancel₀ _ (mul_pos Plot.ζp (sub_pos.mpr I.vΩ)).ne').symm

theorem apply_chord : Transfer L.u L.v L.p R.b I.Z R.price R.loss R.F := by
  have hζ : 0 < 1 + L.W.coeff 4 := Plot.ζp
  refine ⟨L.uv,L.vp,R.pb,I.pZ,R.price_pos,R.chord,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hζ (sub_pos.mpr (L.uv.trans I.vΩ)))
    rw [R.contact le_rfl L.uv.le P.left,←mul_assoc _ R.price]
    apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr (L.uv.trans (L.vp.trans R.pb))).le
    linarith only [R.price_eq,mul_le_mul_of_nonneg_right R.price_le (sub_pos.mpr L.uv).le]
  apply mul_left_cancel₀ (mul_pos hζ (sub_pos.mpr I.vΩ)).ne'
  rw [R.contact L.uv.le le_rfl P.right,R.price_eq,mul_assoc]

theorem toll : R.loss + 1 / (I.Z - L.v) < 1 / (L.l - L.v) :=
  R.apply_chord.toll.trans (one_div_lt_one_div_of_lt (sub_pos.mpr L.vl)
    (sub_lt_sub_right R.lb _))

theorem endpoint : P.k * (L.p - R.a) ≤ (1 + L.W.coeff 4) * (L.p - I.Ω) * R.price :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_left R.oa _) R.kp.le).trans (by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right R.price_le (sub_pos.mpr I.Ωp).le)

theorem large : P.k * ((L.p - R.a) * (R.b - L.p)) <
    (1 + L.W.coeff 4) * (L.p - I.Ω) * (R.F L.p * ((I.Z - L.p) - (L.p - L.v) ^ 2 * R.loss)) := by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left R.apply_chord.remote
    (mul_pos Plot.ζp (sub_pos.mpr I.Ωp)))
  rw [← mul_assoc,← mul_assoc _ R.price]
  exact mul_le_mul_of_nonneg_right R.endpoint (sub_pos.mpr R.pb).le

variable (K : Remainder P)

theorem gain :
    (1 / (I.Z - L.p)) * (L.p - L.v) ^ 2 * R.loss * (I.b L.p * I.Y L.p) <
    L.U L.p * K.C L.p := by
  have he := mul_lt_mul_of_pos_left R.large (R.front_pos
    (L.uv.trans L.vp).le I.pW)
  rw [←K.first,R.product,← R.factor (L.uv.trans L.vp).le I.pW,Plot.b]
  have hz := sub_pos.mpr I.pZ
  rw [one_div]
  have eq (a b : ℝ) : (I.Z - L.p)⁻¹ * a * ((b * (I.Z - L.p)) * (R.front L.p * R.F L.p)) =
      a * b * (R.front L.p * R.F L.p) := by field_simp
  rw [mul_assoc (I.Z - L.p)⁻¹,eq]
  linarith only [he]

end Roots

end
end SPR.N9.Quartet

