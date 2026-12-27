import SPR.N9.Tilt.LogJet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The slope of an ordinary quartic divided by a positive affine factor
-/

namespace SPR.N9.DoubleFour

noncomputable section


open Polynomial

/-- Parameters of the actual odd width and the line left after four cuts. -/
structure Width where
  W : ℝ[X]
  k : ℝ
  d : ℝ
  degree : W.natDegree ≤ 4
  coeffs : ∀ i, 0 ≤ W.coeff i
  positive : ∀ x, 0 < x → 0 < W.eval x
  kn : 0 ≤ k
  dp : 0 < d

namespace Width
variable (F : Width) {x : ℝ}

def logW (x : ℝ) := F.W.derivative.eval x / F.W.eval x
def line (x : ℝ) := F.k/(F.k*x+F.d)
def rate (x : ℝ) := 1/x + F.logW x - F.line x
def accel (x : ℝ) :=
  -(1/x^2) + (F.W.derivative.derivative.eval x / F.W.eval x - F.logW x ^ 2)
    + F.line x ^ 2

theorem affine (hx : 0 < x) : 0 < F.k*x + F.d :=
  add_pos_of_nonneg_of_pos (mul_nonneg F.kn hx.le) F.dp

theorem bounds (hx : 0 < x) : 0 ≤ F.line x ∧ F.line x < 1/x := by
  refine ⟨div_nonneg F.kn (F.affine hx).le,?_⟩
  rw [line,div_lt_div_iff₀ (F.affine hx) hx,one_mul]
  exact lt_add_of_pos_right _ F.dp

theorem pos (hx : 0 < x) : 0 < F.rate x := by
  have hh : 0 ≤ F.logW x := (Tilt.Jet.limit F.coeffs F.degree hx (F.positive x hx)).1
  exact sub_pos.mpr ((F.bounds hx).2.trans_le (le_add_of_nonneg_right hh))

theorem first (hx : 0 < x) : x * F.logW x ≤ 4 := by
  have hh : F.logW x ≤ 4/x := (Tilt.Jet.limit F.coeffs F.degree hx (F.positive x hx)).2
  rw [mul_comm]
  exact (le_div_iff₀ hx).mp hh

theorem second (hx : 0 < x) :
    x^2 * (F.W.derivative.derivative.eval x / F.W.eval x) ≤ 3*(x*F.logW x) := by
  rw [logW,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff_of_pos_right (F.positive x hx)]
  suffices x * F.W.derivative.derivative.eval x ≤ 3*F.W.derivative.eval x by
    linarith only [mul_le_mul_of_nonneg_left this hx.le]
  have e : F.W = C (F.W.coeff 0) + C (F.W.coeff 1)*X + C (F.W.coeff 2)*X^2 +
      C (F.W.coeff 3)*X^3 + C (F.W.coeff 4)*X^4 := by
    convert! F.W.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le F.degree) using 1
    simp [Finset.sum_range_succ]
  generalize F.W.coeff 0 = a at e
  have h₁ := F.coeffs 1
  have h₂ := F.coeffs 2
  have h₃ := F.coeffs 3
  rw [e]
  simp [derivative_mul,derivative_pow]
  linarith only [h₁,mul_nonneg h₂ hx.le,mul_nonneg h₃ (sq_nonneg x)]

theorem deriv (hx : 0 < x) : HasDerivAt F.rate (F.accel x) x := by
  have h₁ := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne'
  have h₂ := (F.W.derivative.hasDerivAt x).div (F.W.hasDerivAt x) (F.positive x hx).ne'
  have h₃ := (hasDerivAt_const x F.k).div
    (((hasDerivAt_id' x).const_mul F.k).add_const F.d) (F.affine hx).ne'
  have hw := F.positive x hx
  have hl := F.affine hx
  convert! (h₁.add h₂).sub h₃ using 1
  unfold accel logW line
  field_simp
  ring

end Width

end
end SPR.N9.DoubleFour

