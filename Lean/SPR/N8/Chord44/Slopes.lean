import SPR.N8.Chord44.Tangent

/-!
# Normalized slope equations

The upper price uses the same three coefficients in both directions.
Express the two contributions of B and S as their sum divided by their
product in the reverse equation.
-/

namespace SPR.N8.Chord44.Expanded

noncomputable section

variable (P : Expanded)

def total := P.B+P.toLayout.S
def prod := P.B*P.toLayout.S
def ν := (P.u+2*P.v+3*P.w)/P.R

theorem prod_pos : 0 < P.prod := mul_pos P.Bp P.Sp
theorem prod_eq : P.prod = P.A * P.q := P.Aq_eq.symm

/-- The two-variable part independent of B+S in the forward slope. -/
def firstSlope := P.H+P.L+P.A+3+P.u-2*P.T-2*P.X

/-- Remaining part of the reverse slope. -/
def lastSlope :=
  1 / P.H + 1 / P.L + P.invA + 3 - P.ν - 2 / P.T - 2 / P.X

namespace Sheets

variable {P} (D : P.Sheets)

theorem ep : 0 < D.Q.e := by
  have h := mul_pos (mul_pos (mul_pos P.prod_pos P.Hp) P.Lp) (mul_pos P.Ap P.Rp)
  exact pos_of_mul_pos_right (D.constant.trans_gt h) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem mass :
    (P.T * P.X) ^ 2 * D.Q.e = P.A ^ 2 * P.q * P.H * P.L * P.R := by
  rw [mul_pow,D.constant,← P.Aq_eq]
  ring

theorem front : D.Q.b = P.total + P.firstSlope := by
  unfold total firstSlope
  linarith only [D.slope₁]

theorem last : D.Q.d / D.Q.e = P.total / P.prod + P.lastSlope := by
  have ht := P.Tp
  have hx := P.Xp
  have he := D.ep
  have h₁ : (P.T^2*P.X^2*D.Q.e)*(D.Q.d/D.Q.e+2/P.T+2/P.X) =
      P.T^2*P.X^2*D.Q.d+(2*P.T*P.X^2+2*P.X*P.T^2)*D.Q.e := by
    field_simp
    ring
  have hp := P.prod_pos
  have hh := P.Hp
  have hl := P.Lp
  have ha := P.Ap
  have hr := P.Rp
  have h₂ : (P.T^2*P.X^2*D.Q.e)*(D.Q.d/D.Q.e+2/P.T+2/P.X) =
      (P.T^2*P.X^2*D.Q.e)*(P.total/P.prod+1/P.H+1/P.L+P.invA+3-P.ν) := by
    rw [h₁,D.slope₂,D.constant]
    unfold total prod ν Layout.invA
    have hb := P.Bp
    have hs := P.Sp
    field_simp
    ring
  have hh' := mul_left_cancel₀
    (mul_pos (mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hx)) he).ne' h₂
  unfold lastSlope
  linarith only [hh']

end Sheets
end
end SPR.N8.Chord44.Expanded
