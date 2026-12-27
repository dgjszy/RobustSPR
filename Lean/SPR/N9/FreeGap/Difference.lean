import SPR.N9.FreeGap.Square

/-!
# Factor the linear deficit and the geometric mean separately
-/

noncomputable section
namespace SPR.N9.FreeGap

namespace Data
variable (B : Data)

def cut (κ : ℝ) := B.g * (1 + κ * B.L) / (B.L - B.D)

theorem difference (κ : ℝ) :
    (B.D + B.g) * (B.left κ - B.rightCost κ - B.tax) =
      (B.E + B.L) * (1 - B.ν * B.g) * (1 - B.cut κ) - (1 / B.n) * B.L * (1 - κ * B.g)-
      B.j * B.g * (B.L + B.D + B.g + κ * B.L * B.D) := by
  have hr : B.R = B.S - 1 / B.n + B.j * B.D := by linarith only [B.sr]
  have hp := B.margin
  have hq := B.total
  have hn := B.np
  rw [← B.right,left,rightCost,tax,cut,hr]
  field_simp
  ring

theorem product (κ : ℝ) :
    B.rightCost κ * B.tax =
      (B.E + B.L) * (1 - B.ν * B.g) * B.j * B.cut κ := by
  rw [← B.right,cut,rightCost,tax]
  ring

/-- Scaling both sides of the square - root comparison by the same factor. -/
theorem scaled {κ t W P Q : ℝ} (hk : 0 ≤ κ) (h : B.Strict κ)
    (ht : 0 < t) (hw : W = t * (B.left κ - B.rightCost κ - B.tax))
    (hp : P * Q = t^2 * (B.rightCost κ * B.tax)) : 2 * Real.sqrt (P * Q) < W := by
  rw [hw,hp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le,mul_left_comm]
  exact mul_lt_mul_of_pos_left (B.strict_deficit hk h) ht

end Data

end SPR.N9.FreeGap
end
