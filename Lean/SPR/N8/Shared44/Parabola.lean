import SPR.N8.Shared44.Shape

/-!
# A single parabola controls the value and the derivative
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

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

end
end SPR.N8.Shared44
