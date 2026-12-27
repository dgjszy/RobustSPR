import SPR.N8.Chord44.Price
import SPR.N8.Chord44.Difference

/-!
# Algebra of the common chord

Separate the width cost from the two slope equations. The first three
width coefficients now enter only through their sum R - 1.
-/

namespace SPR.N8.Chord44.Expanded

noncomputable section

variable (P : Expanded)

/-- The whole change from p to its lower bound D. -/
def excess := 2*(P.p-P.D)*(1-P.invA*P.W/P.p)*(1-P.σ)

theorem width_cancel :
    -P.invA * P.u - P.q * P.ν + P.cost = -(P.invA + P.θ ^ 2) * (P.R - 1) := by
  have h : P.q*P.ν = P.θ^2*(P.u+2*P.v+3*P.w) := by
    rw [P.θq,ν]
    ring
  rw [h]
  unfold cost R
  ring

theorem excess_eq :
    2 * (P.p + P.invA * P.ell) * (1 - P.σ) =
      P.excess + 2 * (P.D + P.invA * P.θ * P.mean - P.R * P.θ / P.mean -
        P.invA * P.θ ^ 2 * P.X * P.Y) := by
  have h : P.D*P.σ = P.R*P.θ/P.mean := by
    rw [σ,← P.Dxy]
    ring
  have k : P.W*P.σ = P.θ^2*P.X*P.Y := by
    have hm := P.mp
    rw [σ,W]
    field_simp
  have s : P.p*(P.invA*P.W/P.p) = P.invA*P.W := mul_div_cancel₀ _ P.pp.ne'
  rw [← h,mul_assoc (P.invA*P.θ^2),mul_assoc P.invA (P.θ^2),← mul_assoc (P.θ^2),← k]
  unfold excess ell
  have r : P.invA*P.θ*P.mean = P.invA*P.W := (mul_assoc _ _ _)
  rw [r]
  linear_combination 2*(1-P.σ)*s

def base :=
  2 * (P.D + P.invA * P.θ * P.mean - P.R * P.θ / P.mean - P.invA * P.θ ^ 2 * P.X * P.Y) - 1
    -P.invA * (P.H + P.L + 3 - 2 * P.X - 2 * P.Y - P.q)
    +P.q * (1 / P.H + 1 / P.L + 3 - 2 / P.X - 2 / P.Y) - (P.invA + P.θ ^ 2) * (P.R - 1)

theorem balance : P.defect + P.cost = P.base + P.excess := by
  unfold defect base
  rw [P.excess_eq]
  linear_combination P.width_cancel

end
end SPR.N8.Chord44.Expanded
