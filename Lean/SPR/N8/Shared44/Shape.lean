import SPR.N8.Scale44.Geometry

/-!
# The quadratic at the second weak even root

The extremal slope Z uses y in place of h. The physical quadratic will
supply the strict linear curvature bound.
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

def cap (y j : ℝ) := (y+j+2*y*j)/(2+y+j)

theorem cap_lt {y j : ℝ} (hp : 0 < j) (h : j < y) : 2 * cap y j < y + j := by
  have hy := hp.trans h
  unfold cap
  field_simp
  linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)]

theorem cap_pos {y j : ℝ} (hp : 0 < j) (hy : 0 < y) : 0 < cap y j := by
  unfold cap
  positivity

/-- Value f(0)=1 in coordinates centered at s. -/
structure Shape (G : Geometry) where
  e : ℝ
  C : ℝ
  cp : 0 < C

namespace Shape

variable {G : Geometry} (Q : Shape G)

/-- Only the branch above the harmonic threshold uses the
parabolic upper bound. All readings are independent of this bound. -/
class Tight : Prop where
  lo : -1 < Q.e
  hi : Q.e < cap G.y G.j
  bound : Q.C < cap G.y G.j + (cap G.y G.j - 1) * Q.e

def f (t : ℝ) := 1-2*Q.e*t+Q.C*t^2

def σ := (2+G.y+2*Q.e-G.j)/(2*(1+G.y))
def parabola (t : ℝ) := (1-Q.σ)*(1+t)^2+Q.σ*(1-G.y*t)^2

theorem jp (G : Geometry) : G.j < G.y := G.jh.trans G.hy

theorem at_zero : Q.f 0 = 1 := by simp [f]

variable [T : Q.Tight]
include T

theorem σp : 0 < Q.σ := div_pos (by linarith only [T.lo,jp G])
  (mul_pos (by norm_num) (add_pos zero_lt_one G.yp))

theorem σ1 : Q.σ < 1 := by
  rw [σ,div_lt_one (mul_pos (by norm_num) (add_pos zero_lt_one G.yp))]
  linarith only [T.hi,cap_lt G.jp (jp G)]

omit T in
theorem σ_eq : Q.σ * (2 * (1 + G.y)) = 2 + G.y + 2 * Q.e - G.j :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) (add_pos zero_lt_one G.yp)).ne'

theorem compare_neg :
    (1 + G.b * cap G.y G.j) ^ 2 * Q.f (-1) <
    (1 + cap G.y G.j) ^ 2 * Q.f (-G.b) := by
  let z := cap G.y G.j
  have hz : 0 < z := cap_pos G.jp G.yp
  have h₁ : 0 < (1+G.b*z)^2-G.b^2*(1+z)^2 := by
    rw [← mul_pow]
    apply sub_pos.mpr
    exact pow_lt_pow_left₀ (by linarith only [G.b1])
      (mul_pos G.bp (add_pos zero_lt_one hz)).le (by decide)
  have h₂ := mul_pos (sq_pos_of_pos (sub_pos.mpr G.b1)) (mul_pos (add_pos zero_lt_one hz)
    (sub_pos.mpr T.hi))
  dsimp only [z] at h₁ h₂
  unfold f
  linarith only [h₂,mul_pos h₁ (sub_pos.mpr T.bound)]

end Shape

end
end SPR.N8.Shared44
