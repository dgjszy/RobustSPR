import SPR.N9.TwoPrices.Scale

/-!
# Concentrate both contacts at the later frequency without differentiating twice
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

/-- The ratio of the two distances to the weak root dominates every other ratio. -/
theorem concentrated {A : Vertical.Layout} {E : ℝ[X]} (B : Width E)
    (hu : balance A E A.u) (hv : balance A E A.v) :
    left A.c A.v ^ 2 ≤ 2*left A.a A.v ^ 2 + 2*left A.b A.v ^ 2 +
      right A.w A.v ^ 2 + 2*right A.y A.v ^ 2 + 3*(1/A.v)^2 := by
  have h := mul_le_mul_of_nonneg_right (product_cap B hu hv)
    (left_pos (A.cu.trans A.uv)).le
  have h₀ := earlier A.cp.le A.cu A.uv
  simp only [left,sub_zero] at h₀
  apply le_of_mul_le_mul_left _ (left_pos A.cu)
  have ha := earlier A.ac.le A.cu A.uv
  have hb := earlier A.bc.le A.cu A.uv
  have hw := later A.cu A.uv A.vw
  have hy := later A.cu A.uv (A.vw.trans A.wy)
  unfold left at *
  linarith only [h,h₀,ha,hb,hw,hy]

/-- Positive majorants absorb variations of the earlier two reciprocals. -/
theorem planes {z b R : ℝ} (hr : 0 ≤ R)
    (h : 5 * z ^ 2 + 2 * b ^ 2 ≤ R ^ 2) :
    34*b+66*z ≤ 40*R ∧ 4*b ≤ 3*R := by
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [h,sq_nonneg (66*b-85*z),sq_nonneg b,sq_nonneg z]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,sq_nonneg z,sq_nonneg b]

end
end SPR.N9.TwoPrices
