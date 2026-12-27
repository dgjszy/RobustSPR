import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
# A convex reading and a terminal price shorten the middle pair
-/

namespace SPR.N9.Span

noncomputable section


variable {A B U V K X N : ℝ}

/-- Scale-free version. The price at the late point is used at its actual
distance X. The middle contact is before K. -/
theorem sum_lt (ha : 0 < A) (hb : 0 < B) (hu : 0 < U) (hv : U < V)
    (hk : V < K) (hx : K < X) (hn : X < N)
    (ht : N * (U * V) < A * B * X)
    (hw : A * (U + B) * (K + B) * (N + B) <
      (A + 3 * (X + B)) * (X - U) * (X - K) * (N - X)) : U + V < X := by
  by_contra! hh
  have hp := hu.trans hv
  have hq := hp.trans hk
  have hr := hq.trans hx
  have hs := hr.trans hn
  have h₀ : (X-U)*(X-K) < U*V :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_left hk X)
      (sub_pos.mpr ((hv.trans hk).trans hx)))
      (by linarith only [mul_le_mul_of_nonneg_left hh hr.le])
  have h₁ : (X-U)*(X-K)+B*(X+B) ≤ (U+B)*(K+B) := by
    linarith only [mul_nonneg (sub_nonneg.mpr
      (hh.trans (add_le_add_right hk.le U))) (add_pos hr hb).le]
  have h₂ : A*(U+B)*(K+B)*(N+B) ≥ A*((X-U)*(X-K)+B*(X+B))*N := by
    rw [mul_assoc A]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ ha.le) (le_add_of_nonneg_right hb.le)
      hs.le (by positivity)
  have h₃ : A*B*N < 3*(X-U)*(X-K)*(N-X) := by
    apply (mul_lt_mul_iff_right₀ (add_pos hr hb)).mp
    linarith only [hw,h₂,mul_pos (mul_pos ha hr)
      (mul_pos (sub_pos.mpr ((hv.trans hk).trans hx)) (sub_pos.mpr hx))]
  have h₄ : A*B*N < 3*(U*V)*(N-X) := by
    rw [mul_assoc 3 (X-U)] at h₃
    exact h₃.trans (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left h₀ (by norm_num : (0:ℝ)<3)) (sub_pos.mpr hn))
  linarith only [mul_lt_mul_of_pos_right ht hs,mul_lt_mul_of_pos_right h₄ hr,
    mul_nonneg (mul_pos hu hp).le (sq_nonneg (2*N-3*X)),
    mul_pos (mul_pos hu hp) (sq_pos_of_pos hr)]

end
end SPR.N9.Span

