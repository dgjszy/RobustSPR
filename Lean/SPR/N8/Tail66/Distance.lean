import SPR.N8.Five.Bounds

/-!
# Strengthening the early comparison without normalizing the frequency
-/

namespace SPR.N8.Tail66

open Polynomial

noncomputable section

variable {a v r β τ y : ℝ}

theorem adjust (hr : 0 < r) (ha : 0 < a) (hs : 2 * (a + r) < v)
    (ht : 2 * (v - β) < 2 * r + a) :
    v * (v + a) * (v - β) ≤ (2 * v - a) * β * (a + r) := by
  have hv : 0 < v := by linarith
  have hh : 0 < 2*v-a := by linarith
  have hl : v*(v+a)*(2*r+a) ≤ (2*v-a)*(2*v-2*r-a)*(a+r) := by
    generalize hx : v-2*(a+r) = x
    have h : 0 < x := by linarith
    rw [show v = x+2*(a+r) by linarith]
    apply sub_nonneg.mp
    ring_nf
    positivity
  linarith only [hl,mul_lt_mul_of_pos_left ht (mul_pos hv (add_pos hv ha)),
    mul_lt_mul_of_pos_right ht (mul_pos hh (add_pos ha hr))]

theorem improved (hr : 0 < r) (ha : 0 < a) (hs : 2 * (a + r) < v)
    (ht : 2 * (v - β) < 2 * r + a) (hl : 2 * (a + r) * (β - τ) < a * (v - β)) :
    β * (2 * v ^ 2 + a ^ 2) < 2 * v * (v + a) * τ := by
  have hv : 0 < v := by linarith
  apply lt_of_mul_lt_mul_left _ (add_pos ha hr).le
  linarith only [mul_le_mul_of_nonneg_left (adjust hr ha hs ht) ha.le,
    mul_lt_mul_of_pos_left hl (mul_pos hv (add_pos hv ha))]

end
end SPR.N8.Tail66
