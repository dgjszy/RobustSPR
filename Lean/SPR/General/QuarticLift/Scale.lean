import SPR.General.QuarticLift.Source
import SPR.General.QuarticLift.Contact

/-!
# The rescaled high frequency pairing extends continuously
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- The form after removing a positive squared modulus.
The reciprocal frequency w goes to zero at fixed u. -/
def beam (w D E : ℂ) (Z r B : ℝ) : ℝ :=
  ((w * D + Z) * star (w * E + B)).re - r * E.re

/-- On the imaginary axis z times the conjugate of its reciprocal is minus one. -/
theorem beam_eq {z : ℂ} (hn : z ≠ 0) (hz : z.re = 0)
    (D E : ℂ) (Z r B : ℝ) :
    beam z⁻¹ D E Z r B =
      ((z⁻¹ * D + Z + z * r) * star (z⁻¹ * E + B)).re := by
  have he : star z = -z := by
    apply Complex.ext <;> simp [hz]
  have h : z * star z⁻¹ = -1 := by
    rw [star_inv₀, he, inv_neg, mul_neg, mul_inv_cancel₀ hn]
  unfold beam
  rw [sub_eq_add_neg, add_mul _ (z * (r : ℂ)), Complex.add_re]
  congr 1
  rw [star_add, star_mul, mul_comm (star E), mul_add, ← mul_assoc,
    mul_right_comm z (r : ℂ), h]
  simp [Complex.mul_re, Complex.mul_im, hz, sub_eq_add_neg]

/-- Inverse frequency parametrized by the square root of ε. -/
def high (v : RowSpace (m + 1)) (x : RowSpace (m + 4)) (R P e u : ℝ) : ℝ :=
  let w := axis (-(e / Real.sqrt u))
  beam w (back (rest (rest (rest (rest x)))) w)
    (back (rest v) w - R * u + P * (u : ℂ) ^ 2)
    (top (rest (rest (rest x))) - u * top (rest x))
    (top (rest (rest x)) - u * top x) (top v - u)

theorem high_zero (v : RowSpace (m + 1)) (x : RowSpace (m + 4)) (R P u : ℝ) :
    high v x R P 0 u = face (top (rest v)) (top v) R P (top (rest (rest (rest x))))
      (top (rest (rest x))) (top (rest x)) (top x) u := by
  simp [high, beam, face, ← Complex.ofReal_pow, axis]

theorem high_continuous (v : RowSpace (m + 1)) (P u : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × RowSpace (m + 4) ↦ high v p.2 p.1.1 P p.1.2 u) := by
  let w (p : (ℝ × ℝ) × RowSpace (m + 4)) := axis (-(p.1.2 / Real.sqrt u))
  have hw : Continuous w := by unfold w axis; fun_prop
  have hd : Continuous (fun p ↦ back (rest (rest (rest (rest p.2)))) (w p)) :=
    continuous_back.comp (f := fun p : (ℝ × ℝ) × RowSpace (m + 4) ↦
      (rest (rest (rest (rest p.2))), w p))
      ((show Continuous (fun p : (ℝ × ℝ) × RowSpace (m + 4) ↦
      rest (rest (rest (rest p.2)))) by fun_prop).prodMk hw)
  have he : Continuous (fun p ↦ back (rest v) (w p)) :=
    continuous_back.comp (f := fun p ↦ (rest v, w p)) (continuous_const.prodMk hw)
  unfold w at hd he
  simp only [high, beam]
  unfold axis at *
  fun_prop

end
end SPR.General.QuarticLift
