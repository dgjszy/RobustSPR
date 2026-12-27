import SPR.General.QuarticLift.Transport

/-!
# A compact surface for uniform positivity at high frequencies
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Homogenize the rescaled squared frequency u = p/q to degree three. -/
def plane (w D E : ℂ) (A B R P Z r T v p q : ℝ) : ℝ :=
  (((q : ℂ) * (w * D + Z) - p * T) * star
    (w * ((q : ℂ) ^ 2 * E - R * p * q + P * (p : ℂ) ^ 2) + (q : ℂ) ^ 2 * B - p * q)).re -
  (q * r - p * v) * (q ^ 2 * A - R * p * q + P * p ^ 2)

theorem plane_zero (D E : ℂ) (B R P Z r T v p q : ℝ) :
    plane 0 D E E.re B R P Z r T v p q =
      (q * Z - p * T) * (q ^ 2 * B - p * q) -
        (q * r - p * v) * (q ^ 2 * E.re - R * p * q + P * p ^ 2) := by
  simp only [plane, zero_mul, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub]
  simp [pow_two]

theorem plane_eq (w D E : ℂ) (B R P Z r T v u q : ℝ) :
    plane w D E E.re B R P Z r T v (u * q) q =
      q ^ 3 * beam w D (E - R * u + P * (u : ℂ) ^ 2) (Z - u * T) (r - u * v) (B - u) := by
  let F := E - R * u + P * (u : ℂ) ^ 2
  have h₁ : (q : ℂ) * (w * D + Z) - ((u * q : ℝ) : ℂ) * T =
      q * (w * D + ((Z - u * T : ℝ) : ℂ)) := by push_cast; ring
  have h₂ : w * ((q : ℂ) ^ 2 * E - R * ((u * q : ℝ) : ℂ) * q + P * ((u * q : ℝ) : ℂ) ^ 2) +
      (q : ℂ) ^ 2 * B - ((u * q : ℝ) : ℂ) * q = (q : ℂ) ^ 2 * (w * F + ((B - u : ℝ) : ℂ)) := by
    unfold F
    push_cast
    ring
  have h₃ : F.re = E.re - R * u + P * u ^ 2 := by
    simp [F, ← Complex.ofReal_pow]
  rw [plane, h₁, h₂, beam]
  change _ = q ^ 3 * (((w * D + ((Z - u * T : ℝ) : ℂ)) * star (w * F + ((B - u : ℝ) : ℂ))).re -
    (r - u * v) * F.re)
  rw [h₃, star_mul, ← Complex.ofReal_pow]
  simp only [Complex.star_def, Complex.conj_ofReal, mul_comm _ ((q ^ 2 : ℝ) : ℂ),
    mul_mul_mul_comm (q : ℂ) _ ((q ^ 2 : ℝ) : ℂ), ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

end
end SPR.General.QuarticLift
