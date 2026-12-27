import SPR.N9.Quartet.Scalar

/-!
# Positive coefficients when the initial main rate reaches both poles
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Scalar


variable {m p k q e D r R : ℝ}

theorem slope_pos (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hk : k ≤ 2) :
    0 < slope m p k q := by
  have hn := sub_nonneg.mpr hk
  unfold slope
  positivity

theorem sign (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hk : 0 < m + k) :
    0 < first m p k q ∧ 0 < second m p k q ∧ 0 < last m p k q := by
  unfold first second last
  refine ⟨mul_pos (by positivity) ?_,mul_pos (by positivity) ?_,mul_pos (by positivity) ?_⟩
  · field_simp
    linarith only [hk,hm]
  · field_simp
    linarith only [mul_pos hk (add_pos zero_lt_one hq),mul_pos hm (add_pos zero_lt_one
      (mul_pos (show (0:ℝ) < 2 by norm_num) hq))]
  field_simp
  linarith only [hk,hp,mul_pos hq hp]

theorem zero_loss (hm : 0 < m) (he : p = m + 1) (hq : 0 < q) (hk : 0 < m + k) (hu : k ≤ 2)
    (hr : 0 < R) (hr' : R < m / p) (hv : 0 < D) (hd : D = R + (e - 1) * (1 + q)) :
    0 < lhs m p k q e D R (2 * q) 0 := by
  have hp : 0 < p := by linarith only [he,hm]
  have hz := div_pos hm hp
  let r := R / (m / p)
  have h₀ : 0 < r := div_pos hr hz
  have h₁ : 0 < 1 - r := sub_pos.mpr ((div_lt_one hz).mpr hr')
  have heq : R = m / p * r := (mul_div_cancel₀ _ hz.ne').symm
  rw [heq] at hd ⊢
  rw [flat hm he hq hd]
  have hs := slope_pos hm hp hq hu
  obtain ⟨hf,hg,hl⟩ := sign hm hp hq hk
  positivity

end Scalar

end
end SPR.N9.Quartet

