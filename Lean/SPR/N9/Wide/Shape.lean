import SPR.N9.Wide.Scale

/-!
# The quadratic bound from Shared44 on the enlarged geometry
-/
namespace SPR.N9.Wide
noncomputable section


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


namespace Shape

variable {G : Geometry} (Q : Shape G)

set_option maxHeartbeats 750000 in
-- Collect the two cubics after clearing the positive linear denominators.
private theorem identity (t : ℝ) :
    (1 - G.j * t) * Q.parabola t - (1 - G.y * t) * Q.f t =
    (1 - G.y * t) * t ^ 2 * (cap G.y G.j + (cap G.y G.j - 1) * Q.e - Q.C) +
      t ^ 2 * (G.y - G.j) * (2 * G.j + G.y + 3 + t * (2 + G.j - G.j * G.y)) * (G.y + G.j - 2 * Q.e)/
        (2 * (2 + G.y + G.j)) := by
  have hj := G.jp
  have hy := G.yp
  unfold parabola f σ cap
  field_simp
  ring

/-- The linear factor is positive up to the pole, including the left endpoint. -/
theorem bracket {t : ℝ} (ht : -1 ≤ t) (hy : 0 < 1 - G.y * t) :
    0 < 2 * G.j + G.y + 3 + t * (2 + G.j - G.j * G.y) := by
  linarith only [mul_nonneg (add_nonneg (by norm_num : (0:ℝ) ≤ 2) G.jp.le)
    (sub_nonneg.mpr ht),mul_pos G.jp hy,G.yp]

variable [T : Q.Tight]
include T

theorem upper {t : ℝ} (ht : -1 ≤ t) (hy : 0 < 1 - G.y * t) (hn : t ≠ 0) :
    (1 - G.y * t) * Q.f t < (1 - G.j * t) * Q.parabola t := by
  apply sub_pos.mp
  rw [Q.identity]
  have h₁ := sub_pos.mpr (jp G)
  have h₂ := bracket ht hy
  have h₃ : 0 < G.y+G.j-2*Q.e := by
    linarith only [T.hi,cap_lt G.jp (jp G)]
  have h₄ := sub_pos.mpr T.bound
  have h₅ := sq_pos_of_ne_zero hn
  have hj := G.jp
  have hh := G.yp
  positivity

theorem root :
    (1 + G.y) * Q.f (-1) < (1 + G.j) * Q.σ * (1 + G.y) ^ 2 := by
  have hh := Q.upper (le_refl (-1)) (by simpa using add_pos zero_lt_one G.yp) (by norm_num)
  simpa [parabola,mul_assoc] using hh

end Shape


def ev (G : Geometry) (t : ℝ) := (1+t)*t*(1-G.h*t)*(1-G.l*t)
def od (G : Geometry) (t : ℝ) := (1+t/G.s)*(1-G.d*t)*(1-G.j*t)*(1+t/G.c)
def low (G : Geometry) (t : ℝ) := (1-G.K*t)*(1-G.N*t)*(1+t/G.i)

end
end SPR.N9.Wide
