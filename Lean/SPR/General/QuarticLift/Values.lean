import SPR.General.QuarticLift.Source
import SPR.General.QuarticLift.Candidate

/-!
# The exact high frequency identities
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {z : ℂ} {e u : ℝ}

theorem tested_source (v : RowSpace (m + 1)) (hn : z ≠ 0) (R P : ℝ)
    (hy : ((e ^ 2 : ℝ) : ℂ) * z ^ 2 = -u) :
    Segment.value (source (m + 1) (polynomial v) R P (e ^ 2)) z =
      (z⁻¹*(back (rest v) z⁻¹ - R * u + P * (u:ℂ)^2) + ((top v - u:ℝ):ℂ)) * z^(m + 1) := by
  rw [value_source v hn, hy, pow_succ z m, mul_comm (z ^ m), ← mul_assoc]
  push_cast
  rw [add_mul _ _ z, mul_right_comm z⁻¹, inv_mul_cancel₀ hn]
  ring

theorem tested_candidate (x : RowSpace (m + 4)) (hn : z ≠ 0)
    (hy : ((e ^ 2 : ℝ) : ℂ) * z ^ 2 = -u) :
    Segment.value (candidate x (e ^ 2)) z =
      (z⁻¹ * back (rest (rest (rest (rest x)))) z⁻¹ +
       ((top (rest (rest (rest x))) - u * top (rest x) : ℝ) : ℂ) +
       z * ((top (rest (rest x)) - u * top x : ℝ) : ℂ)) * z ^ (m + 1) := by
  rw [candidate_eq, peel, peel]
  simp only [Segment.value, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    Complex.coe_algebraMap, Complex.ofReal_mul]
  rw [show eval₂ (algebraMap ℝ ℂ) z (polynomial (rest (rest (rest (rest x))))) = _
      from value_back _ hn]
  have hx : (u : ℂ) = -((e ^ 2 : ℝ) : ℂ) * z ^ 2 := by rw [neg_mul, hy, neg_neg]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, hx, pow_add, pow_one]
  linear_combination -(z ^ m * back (rest (rest (rest (rest x)))) z⁻¹) *
    (inv_mul_cancel₀ hn)

theorem rescale (he : 0 < e) (hu : 0 < u) :
    let z := axis (Real.sqrt u / e)
    z ≠ 0 ∧ z⁻¹ = axis (-(e / Real.sqrt u)) ∧ ((e ^ 2 : ℝ) : ℂ) * z ^ 2 = -u := by
  dsimp only
  refine ⟨axis_ne_zero (div_pos (Real.sqrt_pos.mpr hu) he).ne', ?_, ?_⟩
  · rw [RawBox.inv_axis, inv_div]
  unfold axis
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hu.le]
  have h : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp

end
end SPR.General.QuarticLift
