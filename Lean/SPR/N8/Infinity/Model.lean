import SPR.N8.Infinity.Chart
import SPR.N8.Infinity.Residual

/-!
# Projective residuals in a single physical model

The affine residual contributes one weighted average of i/v and one.
The cubic yields a similar coefficient and a monic quadratic. Outside
the interval from -1 to 0 the quadratic is nonnegative, which suffices
for the subsequent real estimates.
-/

namespace SPR.N8.Infinity

open Polynomial Set

noncomputable section

/-- Coefficients of the normalized residuals. N is the constant term,
not its square root. -/
structure Model extends Physical where
  β : ℝ
  γ : ℝ
  n : ℝ
  N : ℝ
  ub : β ∈ Icc (i/v) 1
  vc : γ ∈ Icc (i/v) 1
  affine : ∀ x y : ℝ, x+y ≠ 0 →
    (x+y) * U.eval (toLayout.atXY x y) = U.eval v * (x+β*y)
  cubic : ∀ x y : ℝ, x+y ≠ 0 →
    (x+y)^3 * V.eval (toLayout.atXY x y) =
      V.eval v * (x+γ*y) * (x^2+2*n*x*y+N*y^2)

namespace Physical

variable (P : Physical)
include P

theorem affine_eval (z : ℝ) : P.U.eval z = P.U.coeff 0 + P.U.coeff 1 * z := by
  rw [eval_eq_sum_range' (show P.U.natDegree < 2 from Nat.lt_succ_of_le P.degU)]
  simp [Finset.sum_range_succ]

theorem affine_ratio : P.U.eval P.i / P.U.eval P.v ∈ Icc (P.i / P.v) 1 := by
  have h₁ := top_nonneg P.degU P.posU
  have h₀ : 0 ≤ P.U.coeff 0 := by rw [coeff_zero_eq_eval_zero]; exact P.posU _ le_rfl
  constructor
  · apply (div_le_div_iff₀ P.v_pos P.Uv).mpr
    rw [P.affine_eval,P.affine_eval]
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr P.iv.le)]
  · apply (div_le_one P.Uv).mpr
    rw [P.affine_eval,P.affine_eval]
    exact add_le_add_right (mul_le_mul_of_nonneg_left P.iv.le h₁) _

/-- Form both residuals in exactly the same basis. -/
theorem model : Nonempty Model := by
  obtain ⟨c,hc,n,N,h⟩ := lift3_factor P.i_pos P.iv P.degV P.posV P.Vv
  refine ⟨⟨P,_,c,n,N,P.affine_ratio,hc,?_,?_⟩⟩
  · intro x y he
    have hv := P.Uv
    rw [show P.U.eval P.v * (x + P.U.eval P.i / P.U.eval P.v * y) =
        P.U.eval P.v * x + P.U.eval P.i * y by field_simp]
    rw [P.affine_eval,P.affine_eval,P.affine_eval,Layout.atXY]
    field_simp
    ring
  · intro x y he
    rw [Layout.atXY,← lift3_eval P.degV _ _ _ _ he]
    exact h x y

end Physical

namespace Model

variable (P : Model)

theorem bp : 0 < P.β := P.chart.op.trans_le P.ub.1
theorem gamma_pos : 0 < P.γ := P.chart.op.trans_le P.vc.1

/-- The quadratic stays nonnegative on both outer rays. -/
theorem outer (x : ℝ) (hx : x < -1 ∨ 0 ≤ x) : 0 ≤ x ^ 2 + 2 * P.n * x + P.N := by
  have hi := P.i_pos
  have hv := P.v_pos
  have hc := P.gamma_pos
  have hx' : x+1 ≠ 0 := by rcases hx with h|h <;> linarith
  have hu : 0 ≤ P.atXY x 1 := by
    rw [Layout.atXY,mul_one]
    rcases hx with h | h
    · apply div_nonneg_of_nonpos
      · nlinarith only [P.iv,mul_neg_of_pos_of_neg hv (show x+1 < 0 by linarith)]
      · linarith
    · positivity
  have he := P.cubic x 1 hx'
  simp only [mul_one,one_pow] at he
  rcases hx with hx | hx
  · have hm : x+P.γ < 0 := by linarith only [hx,P.vc.2]
    have hs : (x+1)^3 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
    have hl := mul_nonpos_of_nonpos_of_nonneg hs (P.posV _ hu)
    rw [he] at hl
    exact nonneg_of_mul_nonpos_right hl (mul_neg_of_pos_of_neg P.Vv hm)
  · have hl := mul_nonneg (show 0 ≤ (x+1)^3 by positivity) (P.posV _ hu)
    rw [he] at hl
    exact nonneg_of_mul_nonneg_right hl (mul_pos P.Vv (by positivity))

end Model

end
end SPR.N8.Infinity
