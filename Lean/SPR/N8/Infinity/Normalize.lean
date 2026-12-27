import SPR.N8.Infinity.LeftRaw
import SPR.N8.Infinity.RightRaw

/-!
# Dimensionless inequalities on the two windows

All normalizing factors P and Q are strictly positive. In the left
inequality the exact contact product is still present. The same
inequality covers the sign refinement when n is nonpositive.
-/

namespace SPR.N8.Infinity.Model

open Set

noncomputable section

variable (M : Model) {t : ℝ}

private theorem mul₁ (p q a b c d e : ℝ) :
    p ^ 3 * q ^ 6 * (a * b * c * d * e ^ 4) =
      p * a * (q * b) * (p * c) * (q * d) * (p * (q * e) ^ 4) := by ring

private theorem mul₂ (p q k a b c d : ℝ) (hk : k * q = p) :
    p ^ 3 * q ^ 6 * ((a * b) ^ 2 * k * c * d ^ 3) =
      (p * a * (p * b)) ^ 2 * (q ^ 2 * c) * (q * d) ^ 3 := by
  subst p
  ring

private theorem mul₃ (q a b c d e f : ℝ) :
    q ^ 6 * (a * b * c * d * (e * f)) =
      q * a * (q * b) * (q * c) * (q * d) * (q * e * (q * f)) := by ring

private theorem mul₄ (q a b : ℝ) :
    q ^ 6 * (a ^ 2 * b ^ 2) = (q * a) ^ 2 * (q * b) ^ 2 * q ^ 2 := by ring

theorem norm_left (ht : t ∈ Ico (0 : ℝ) 1) {X : ℝ}
    (hX : M.chart.P ^ 2 + 2 * M.n * M.chart.P * t + M.N * t ^ 2 ≤ M.chart.Q ^ 2 * X) :
    let c := M.chart
    (1 - t) * (c.k + t) * (1 - c.α) * (c.k + c.r) * (c.k + c.J * t) ^ 4 <
      ((1 - c.α * t) * (1 - c.contact * t)) ^ 2 * c.k * X * (c.k + c.J) ^ 3 := by
  let c := M.chart
  have he := M.left_raw ht hX
  have h₁ : c.P-c.P*t = c.P*(1-t) := by ring
  have h₂ : c.P+c.Q*t = c.Q*(c.k+t) := by rw [mul_add,mul_comm _ c.k,c.PQ]
  have h₃ : c.P-c.A = c.P*(1-c.α) := by rw [mul_sub,mul_one,mul_comm _ c.α,c.AP]
  have h₄ : c.P+c.R = c.Q*(c.k+c.r) := by
    rw [mul_add,mul_comm _ c.k,c.PQ,mul_comm _ c.r,c.RQ]
  have h₅ : c.P+c.J*c.Q*t = c.Q*(c.k+c.J*t) := by
    rw [mul_add,mul_comm _ c.k,c.PQ,← mul_assoc,mul_comm c.Q c.J]
  have h₆ : c.P-c.A*t = c.P*(1-c.α*t) := by
    rw [mul_sub,mul_one,← mul_assoc,mul_comm _ c.α,c.AP]
  have h₇ : c.P-c.contact*c.P*t = c.P*(1-c.contact*t) := by ring
  have h₈ : c.P+c.J*c.Q = c.Q*(c.k+c.J) := by
    rw [mul_add,mul_comm _ c.k,c.PQ,mul_comm c.Q c.J]
  dsimp only at he ⊢
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos (pow_pos c.pp 3) (pow_pos c.qp 6)).le
  convert he using 1
  · exact mul₁ _ _ _ _ _ _ _
  · exact mul₂ _ _ _ _ _ _ _ c.PQ

theorem norm_right (ht : t ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    (1 + c.k * t) * (1 - t) * (1 + c.α * c.k) * (1 - c.r) * ((1 - c.J * t) * (1 - c.J)) <
      (1 - c.f * t) ^ 2 * (1 - c.h * t) ^ 2 := by
  let c := M.chart
  have he := M.right_raw ht
  have h₁ : c.Q+c.P*t = c.Q*(1+c.k*t) := by
    rw [mul_add,mul_one,← mul_assoc,mul_comm _ c.k,c.PQ]
  have h₂ : c.Q-c.Q*t = c.Q*(1-t) := by ring
  have h₃ : c.Q+c.A = c.Q*(1+c.α*c.k) := by
    rw [mul_add,mul_one,mul_left_comm,mul_comm c.Q c.k,c.PQ,c.AP]
  have h₄ : c.Q-c.R = c.Q*(1-c.r) := by rw [mul_sub,mul_one,mul_comm _ c.r,c.RQ]
  have h₅ : c.Q-c.J*c.Q*t = c.Q*(1-c.J*t) := by ring
  have h₆ : c.Q-c.J*c.Q = c.Q*(1-c.J) := by ring
  have h₇ : c.Q-c.F*t = c.Q*(1-c.f*t) := by
    rw [mul_sub,mul_one,← mul_assoc,mul_comm _ c.f,c.FQ]
  have h₈ : c.Q-c.H*t = c.Q*(1-c.h*t) := by
    rw [mul_sub,mul_one,← mul_assoc,mul_comm _ c.h,c.HQ]
  dsimp only at he ⊢
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈] at he
  apply lt_of_mul_lt_mul_left _ (pow_pos c.qp 6).le
  convert he using 1
  · exact mul₃ _ _ _ _ _ _ _
  · exact mul₄ _ _ _

end
end SPR.N8.Infinity.Model
