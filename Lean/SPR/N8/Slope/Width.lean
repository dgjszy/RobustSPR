import SPR.N8.Slope.Local

/-!
# The shares of a common cubic at the scaling point
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

def p (j : ℕ) := B.D.coeff j*B.v^j/B.D.eval B.v
def ν := F.t*(p (B := B) 1+2*p (B := B) 2+3*p (B := B) 3)
def β := F.t^2*(p (B := B) 2+(3-F.h*F.t)*p (B := B) 3)
def d₃ := F.t^3*p (B := B) 3
def D (z : ℝ) := 1+F.ν*z+F.β*z^2+F.d₃*z^2*(z+F.h)

theorem pos_p (j : ℕ) : 0 ≤ p (B := B) j :=
  div_nonneg (mul_nonneg (B.dw.coeff j) (pow_nonneg B.vpos.le _)) (B.dw.pos _ B.vpos).le

theorem dp (z : ℝ) : B.D.eval (B.v + F.ξ * z) = B.D.eval B.v * F.D z := by
  have hv := B.vpos
  have hd := B.dw.pos _ hv
  unfold D ν β d₃ p t
  rw [SPR.N7.eval_width_degree_three B.dd (B.v+F.ξ*z)]
  field_simp
  rw [SPR.N7.eval_width_degree_three B.dd]
  ring

theorem th' : F.h * F.t < 1 := by linarith only [F.th]

theorem νβ : F.h * F.β ≤ F.ν := by
  have h₁ := mul_nonneg (pos_p (B := B) 1) F.tp.le
  have h₂ := mul_nonneg (mul_nonneg (pos_p (B := B) 2) F.tp.le)
    (show 0 ≤ 2-F.h*F.t by linarith only [F.th'])
  have h₃ := mul_nonneg (mul_nonneg (pos_p (B := B) 3) F.tp.le)
    (show 0 ≤ coeff F.h F.t by
      unfold coeff
      linarith only [F.th',sq_nonneg (F.h*F.t)])
  unfold coeff at h₃
  unfold β ν
  linarith only [h₁,h₂,h₃]

end Axis

end
end SPR.N8.Slope
