import SPR.N9.SplitGain.Read

/-!
# The two strict sides of the common gain envelope
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem third {t : ℝ} (hs : L.s < t) (hd : t < L.d) (hz : L.Q.eval t = 0) :
    L.Y * L.Z t * (t - L.ξ) * (t - L.A) * L.R L.v =
      (t - L.α) * (t - L.i) * L.R t := by
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr (L.rs.trans hs)
  have h₃ := sub_pos.mpr (hd.trans L.dk)
  have h₄ := sub_pos.mpr (hd.trans L.dh)
  have h₅ := sub_pos.mpr (hd.trans (L.dh.trans L.hj))
  have h₆ := sub_pos.mpr (hd.trans (L.dh.trans (L.hj.trans L.jz)))
  have h₇ := sub_pos.mpr (hd.trans (L.dh.trans L.hN))
  have h₈ := sub_pos.mpr (hd.trans (L.dh.trans (L.hN.trans (L.Nn.trans L.nW₄))))
  have h₉ := L.κp
  rw [Q,L.sheet,L.weakX,L.weakC,L.readF,L.readH₁,← neg_sub L.z] at hz
  simp only [mul_neg,neg_mul,← sub_eq_add_neg] at hz
  have he := sub_eq_zero.mp hz
  rw [Y,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_mul_cancel₀ _ (L.R_pos L.vh).ne', Z, fraction, ψ, R]
  field_simp
  convert he.symm using 1 <;> ac_rfl

theorem above : L.Y * L.Z L.u * (L.u - L.ξ) < L.u - L.α := by
  have he := L.third L.su (L.uv.trans L.vd) (L.low.zero false true (by decide) (by decide))
  have hu := L.ui.trans L.iA
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hu).le
  apply lt_of_mul_lt_mul_right _ (L.R_pos L.vh).le
  rw [← neg_sub L.u,mul_neg,neg_mul,he,← neg_sub L.i,mul_neg,neg_mul,neg_neg,neg_sub]
  exact mul_lt_mul (mul_lt_mul_of_pos_left (sub_lt_sub_right L.iA L.u) (sub_pos.mpr L.αu))
    (L.R_mono L.uv L.vh).le (L.R_pos (L.uv.trans L.vh))
    (mul_pos (sub_pos.mpr L.αu) (sub_pos.mpr hu)).le

theorem below : L.v - L.α < L.Y * L.Z L.v * (L.v - L.ξ) := by
  have he := L.third L.sv L.vd (L.high.zero false true (by decide) (by decide))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.Av).le
  apply lt_of_mul_lt_mul_right _ (L.R_pos L.vh).le
  rw [he]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_left L.iA L.v) (sub_pos.mpr L.αv)) (L.R_pos L.vh)

end Frame

end
end SPR.N9.SplitGain

