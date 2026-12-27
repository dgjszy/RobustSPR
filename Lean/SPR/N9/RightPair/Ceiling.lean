import SPR.N9.RightPair.Raise

/-!
# A charge on the entire width, with the true degree-four contribution
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial PairWidth

variable {D : ℝ[X]} {q g ξ K i B : ℝ}

/-- The fourth coefficient is retained in the value and in its growth bound. -/
theorem ceiling (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (he : D.coeff 4 = 1) (hg : 0 < g) (hq : g < q) (hx : 0 < ξ) (hi : i ≤ K)
    (hk : ξ < K) (h : K < g) (hr : D.eval g ≤ (g-ξ)*(g-K)*B) :
    D.eval q / (q*(q-ξ)*(q-K)) ≤ q/(q-i)*((g-i)*B/g^2+(q-g)) := by
  have hh : g^4 ≤ (g-ξ)*(g-K)*B := by
    apply le_trans _ hr
    rw [eval_eq_sum_range' (show D.natDegree < 5 by omega)]
    norm_num [Finset.sum_range_succ,he]
    have h₀ := hc 0
    have h₁ := hc 1
    have h₂ := hc 2
    have h₃ := hc 3
    linarith only [h₀,mul_nonneg h₁ hg.le,mul_nonneg h₂ (sq_nonneg g),
      mul_nonneg h₃ (pow_pos hg 3).le]
  have a := hg.trans hq
  have b := sub_pos.mpr (h.trans hq)
  have c := sub_pos.mpr (hk.trans (h.trans hq))
  have d := sub_pos.mpr (hi.trans_lt (h.trans hq))
  have h₁ := (move hc hd he hg hq).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hr _) (pow_pos a 3).le)
  have h₂ := raise hg hq hx hi hk h hh
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hg a)
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos a d).le,
    mul_le_mul_of_nonneg_right h₂ (pow_pos a 3).le]

end
end SPR.N9.RightPair
