import SPR.N9.RightPair.Together
import SPR.N9.PairWidth.Growth

/-!
# A quartic charged at one earlier physical root
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial PairWidth

variable {q g ξ K i B : ℝ}

/-- Remove the monic quartic term before transporting the value. -/
theorem move {D : ℝ[X]} (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (he : D.coeff 4 = 1) (hg : 0 < g) (hq : g < q) :
    D.eval q * g^3 ≤ (D.eval g + g^3*(q-g))*q^3 := by
  have hv := hg.trans hq
  rw [eval_eq_sum_range' (show D.natDegree < 5 by omega),
    eval_eq_sum_range' (show D.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,he]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hq.le 3) (hc 0),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hq.le 2)
      (mul_nonneg (hc 1) (mul_pos hg hv).le),
    mul_le_mul_of_nonneg_left hq.le
      (mul_nonneg (hc 2) (mul_pos (sq_pos_of_pos hg) (sq_pos_of_pos hv)).le)]

private theorem lessen {a b c : ℝ} (hu : a ≤ b) (h : g < q)
    (hc : g^3 ≤ (g-c)*B) :
    ((g-b)*(g-c)*B+g^3*(q-g))*(q-a) ≤
      ((g-a)*(g-c)*B+g^3*(q-g))*(q-b) := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr h).le)
    (sub_nonneg.mpr hc)]

theorem raise (hg : 0 < g) (hq : g < q) (hx : 0 < ξ) (hi : i ≤ K)
    (hk : ξ < K) (h : K < g) (hh : g^4 ≤ (g-ξ)*(g-K)*B) :
    ((g-ξ)*(g-K)*B+g^3*(q-g)) * (q*(q-i)) ≤
      (g*(g-i)*B+g^3*(q-g))*((q-ξ)*(q-K)) := by
  have ht := sub_pos.mpr h
  have hy := sub_pos.mpr (hk.trans h)
  have hp := pos_of_mul_pos_right ((pow_pos hg 4).trans_le hh) (mul_pos hy ht).le
  have hv : g^3 ≤ (g-K)*B := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hh,mul_pos hx (mul_pos ht hp)]
  have hw : g^3 ≤ (g-0)*B := hv.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (hx.trans hk).le _) hp.le)
  have h₁ := lessen hx.le hq hv
  have h₂ := lessen hi hq hw
  simp only [sub_zero] at h₁ h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr (hi.trans_lt (h.trans hq))).le,
    mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr (hk.trans (h.trans hq))).le]

end
end SPR.N9.RightPair
