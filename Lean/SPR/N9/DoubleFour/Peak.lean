import Mathlib.Tactic

/-!
# A uniform bound for the two remaining right poles
-/

namespace SPR.N9.DoubleFour

noncomputable section


private theorem fourth {z : ℝ} (hz : 0 < z) :
    4 / (z + 1) ^ 2 - 1 / z ^ 2 < 5/24 := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (z-5/3))
    (show 0 ≤ 5*z^2+80*z/3+8 by positivity),hz]

theorem two_right {U V D s : ℝ} (h₁ : U < V) (h₂ : V < D) (hs : 1 / 2 < s)
    (he : s ^ 2 = 1 - D) :
    4/((1-U)*(1-V))-1/((D-U)*(D-V)) < 10/3 := by
  have hp := mul_pos (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₂)
  let x := Real.sqrt ((D-U)*(D-V))
  have hx : 0 < x := Real.sqrt_pos.mpr hp
  have hsq : x^2 = (D-U)*(D-V) := Real.sq_sqrt hp.le
  have hm : 2*x ≤ (D-U)+(D-V) := by
    apply le_of_pow_le_pow_left₀ (n := 2)
      (by decide) (add_pos (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₂)).le
    linarith only [hsq,sq_nonneg (U-V)]
  have ha : (x+s^2)^2 ≤ (1-U)*(1-V) := by
    rw [he]
    linarith only [hsq,mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-D by rw [← he]; positivity)]
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
    (sq_pos_of_pos (by positivity)) ha
  have ht : 0 < s := by linarith only [hs]
  have hz := div_pos hx (pow_pos ht 2)
  have hz' := fourth hz
  have hc : s^4 * (4/(x+s^2)^2-1/x^2) < 5/24 := by
    rw [div_add_one (pow_ne_zero 2 ht.ne'),div_pow,div_pow,div_div_eq_mul_div,
      div_div_eq_mul_div] at hz'
    convert hz' using 1
    ring
  have hn := pow_lt_pow_left₀ hs (by norm_num) (by decide : 4 ≠ 0)
  rw [← hsq]
  apply lt_of_le_of_lt (sub_le_sub h₃ (le_refl _))
  apply (mul_lt_mul_iff_right₀ (pow_pos ht 4)).mp
  linarith only [hc,hn]

end
end SPR.N9.DoubleFour

