import SPR.N9.SupportCut.Contact

/-!
# Removing the tangent of a sextic divided by a quadratic

On the pole gap we only need the value and first derivative at the right pin.
The quotient keeps all remaining terms, including a possible further zero.
-/
namespace SPR.N9.SupportCut
noncomputable section
open Polynomial Set Filter Topology

def base (c j t : ℝ) := (t - c) * (j - t)

def line (f : ℝ → ℝ) (v t : ℝ) := f v + (t - v) * deriv f v

variable {c j u v : ℝ} {Y : ℝ[X]} {f : ℝ → ℝ}

/-- The residual is a quartic with a strict negative test at the earlier pin. -/
theorem quotient (hy : Y.natDegree ≤ 6)
    (hc : c < u) (hu : u < v) (hj : v < j)
    (hr : ∀ᶠ t in 𝓝 v, Y.eval t = base c j t * f t)
    (he : Y.eval u = base c j u * f u) (hf : DifferentiableAt ℝ f v)
    (hs : f u < f v - (v - u) * deriv f v) :
    ∃ R : ℝ[X], R.natDegree ≤ 4 ∧ R.eval u < 0 ∧
      ∀ t, Y.eval t = base c j t * line f v t + (t - v) ^ 2 * R.eval t := by
  let U : ℝ[X] := (X - C c) * (C j - X) * (C (f v) + (X - C v) * C (deriv f v))
  have hd : U.natDegree ≤ 6 := by unfold U; compute_degree!
  have ev (t : ℝ) : U.eval t = base c j t * line f v t := by
    simp only [U, base, line, eval_mul, eval_sub, eval_X, eval_add, eval_C]
  have ha := ((hasDerivAt_id' v).sub_const c).mul ((hasDerivAt_id' v).const_sub j)
  have hb := (ha.mul hf.hasDerivAt).congr_of_eventuallyEq hr
  have hder := (Y.hasDerivAt v).unique hb
  have hz : (Y - U).eval v = 0 := by
    rw [eval_sub, hr.self_of_nhds, ev, line, sub_self, zero_mul, add_zero, sub_self]
  have hdv : (Y - U).derivative.eval v = 0 := by
    rw [derivative_sub, eval_sub, hder]
    simp [U, derivative_mul]
  obtain ⟨A, hA⟩ := dvd_iff_isRoot.mpr hz
  have ha0 : A.eval v = 0 := by simpa [hA, derivative_mul] using hdv
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr ha0
  have eq : Y - U = (X - C v) ^ 2 * R := by rw [hA, hR, pow_two, mul_assoc]
  have read (t : ℝ) : Y.eval t = base c j t * line f v t + (t - v) ^ 2 * R.eval t := by
    rw [sub_eq_iff_eq_add'.mp eq, eval_add, ev, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  refine ⟨R,?_,?_, read⟩
  · by_cases h : R = 0
    · simp [h]
    have deg := natDegree_sub_le_of_le hy hd
    rw [eq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) h, natDegree_pow,
      natDegree_X_sub_C] at deg
    omega
  have hp : 0 < base c j u := mul_pos (sub_pos.mpr hc) (sub_pos.mpr (hu.trans hj))
  have hlt : f u < line f v u := by unfold line; linarith only [hs]
  apply neg_of_mul_neg_right _ (sq_nonneg (u - v))
  linarith only [read u, he, mul_lt_mul_of_pos_left hlt hp]

end
end SPR.N9.SupportCut
