import SPR.N8.Long33.Poles

/-!
# The two pole prices at v and at x
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem v_price (hχ : 1 ≤ R.χ R.v) : R.M R.v ≤ 1 := by
  have h₀ : 1 < (R.v - R.i) / (R.v - R.A) :=
    (one_lt_div (sub_pos.mpr H.Av)).mpr (sub_lt_sub_left H.iA _)
  have h₁ : 1 < R.χ R.v * ((R.v - R.i) / (R.v - R.A)) :=
    h₀.trans_le (le_mul_of_one_le_left (zero_lt_one.trans h₀).le hχ)
  have h₂ : R.O / R.N < (R.O - R.v) / (R.N - R.v) := by
    rw [div_lt_div_iff₀ H.Np (sub_pos.mpr H.vN)]
    linarith only [mul_pos H.vp (sub_pos.mpr (H.Nd.trans H.dO))]
  have h₃ : (R.Y - R.v) * (R.O / R.N) < R.line R.v := by
    rw [H.atV]
    exact mul_lt_mul_of_pos
      (lt_mul_of_one_lt_left (sub_pos.mpr H.vY) h₁) h₂ (sub_pos.mpr H.vY)
      (div_pos (sub_pos.mpr H.vO) (sub_pos.mpr H.vN))
  have h₄ := mul_lt_mul_of_pos_left h₃ (div_pos H.Np H.Op)
  rw [← H.difference H.vh.ne' H.vl, mul_left_comm, div_mul_div_cancel₀ H.Op.ne',
    div_self H.Np.ne', mul_one] at h₄
  apply le_of_mul_le_mul_left _ H.vp
  linarith only [h₄]

theorem ratio_odd :
    R.C / R.δ < (R.O - 1) / R.O := by
  rw [div_lt_div_iff₀ H.δp H.Op, Frame.C]
  linarith only [H.dO]

theorem x_gain (hχ : 1 ≤ R.χ 1) :
    R.C / R.δ * ((1 - R.A) * (R.N * R.b 1)) / R.z < R.M 1 - R.Y := by
  have h₁ : 1 < (R.Y - 1) / (R.k - 1) :=
    (one_lt_div (sub_pos.mpr H.k1)).mpr (sub_lt_sub_right H.kY _)
  have hb := H.bpos one_pos
  have ht : (1 - R.A) * R.b 1 <
      R.χ 1 * R.b 1 * R.H * ((R.Y - 1) / (R.k - 1)) := by
    rw [mul_comm (1 - R.A)]
    have hv := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb.le hχ)
      (sub_pos.mpr H.A1).le).trans_lt (mul_lt_mul_of_pos_left
        (sub_lt_sub_left H.iA 1) (mul_pos (one_pos.trans_le hχ) hb))
    exact hv.trans (lt_mul_of_one_lt_right
      ((mul_pos hb (sub_pos.mpr H.A1)).trans hv) h₁)
  have he : R.M 1 - R.Y = R.N / R.O * (-R.line 1) := by
    rw [mul_neg, ← H.difference H.h1.ne' H.l1, one_mul, neg_sub]
  rw [he, H.atX]
  have ho := H.Op
  have hz := H.zp
  have h₂ := mul_lt_mul_of_pos H.ratio_odd ht (div_pos H.Cp H.δp)
    ((mul_pos (sub_pos.mpr H.A1) hb).trans ht)
  have h₃ := mul_lt_mul_of_pos_right h₂ (div_pos H.Np hz)
  convert h₃ using 1 <;> ring

theorem x_price (hχ : 1 ≤ R.χ 1) :
    1 + R.m * (R.C / (R.z * R.δ) * R.floor) ≤ R.M 1 := by
  have h₁ := mul_lt_mul_of_pos_left H.unit_pay (div_pos H.Cp (mul_pos H.zp H.δp))
  have e : R.C / (R.z * R.δ) * (R.z * (R.k - 1) + (1 - R.A) * (R.N * R.b 1)) =
      R.C / R.δ * (R.k - 1) + R.C / R.δ * ((1 - R.A) * (R.N * R.b 1)) / R.z := by
    have hz := H.zp
    have hd := H.δp
    field_simp
  rw [e] at h₁
  have h₂ : R.C / R.δ * (R.k - 1) < R.k - 1 := mul_lt_of_lt_one_left (sub_pos.mpr H.k1)
    ((div_lt_one H.δp).mpr (sub_lt_self R.δ one_pos))
  linarith only [h₁, H.x_gain hχ, h₂, H.kY]

end Valid

end
end SPR.N8.Tail33
