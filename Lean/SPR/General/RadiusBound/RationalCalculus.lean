import SPR.General.RadiusBound.RationalTest
import SPR.General.RadiusBound.PickDisk

/-!
# Derivative of the fixed rational test

The slope is a polynomial in the Cayley coordinate. The calculation
identifies the slope used in the exact Bernstein inequalities with both
an analytic disk test and the derivative of the real-line primitive.
-/
namespace SPR.General.RadiusBound.RationalTest

open Complex

noncomputable section

private abbrev k (j : ℕ) : ℂ := (numerator j).1 + I*(numerator j).2

/-- The fixed disk test pulled back to the line by the Cayley coordinate. -/
def diskSlope (z : ℂ) : ℂ :=
  -1 + ((1-z)^2/(2*I)) *
    (∑ j ∈ Finset.range 16, (j : ℂ)*k j*z^(j-1)) / (denominator : ℂ)

theorem differentiable_diskSlope : Differentiable ℂ diskSlope := by
  unfold diskSlope
  fun_prop

private theorem cayley_den_ne (v : ℝ) : (v : ℂ)+1+I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp at he

theorem hasDerivAt_cayley (v : ℝ) :
    HasDerivAt cayley ((1-cayley v)^2/(2*I)) v := by
  have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ)+1) 1 v := by
    simpa using ((hasDerivAt_id v).ofReal_comp).add_const (1 : ℂ)
  have hh := (hl.sub_const I).div (hl.add_const I) (cayley_den_ne v)
  convert! hh using 1
  unfold cayley
  field_simp [cayley_den_ne, I_ne_zero]
  ring

theorem cayleyAt_eq (v : ℝ) : cayleyAt (-1) (v : ℂ) = cayley v := by
  simp [cayleyAt, cayley]

theorem diskSlope_at_cayley (v : ℝ) : diskSlope (cayley v) = slope v := by
  have hD : (denominator : ℂ) ≠ 0 := by norm_num [denominator]
  have hQ : ((v : ℂ)+1)^2+1 ≠ 0 := by
    exact_mod_cast (show (v+1)^2+1 ≠ 0 by positivity)
  have hcv : (1-cayley v)^2/(2*I) = (2*I)*cayley v/(((v : ℂ)+1)^2+1) := by
    have he : ((v : ℂ)+1)^2+1 = ((v : ℂ)+1-I)*((v : ℂ)+1+I) := by
      linear_combination I_sq
    have hs : 1-cayley v = (2*I)/((v : ℂ)+1+I) := by
      unfold cayley
      field_simp [cayley_den_ne]
      ring
    rw [hs, he]
    unfold cayley
    field_simp [cayley_den_ne, show (v : ℂ)+1-I ≠ 0 by
      intro h
      have hi := congrArg Complex.im h
      simp at hi, I_ne_zero]
  unfold diskSlope slope
  rw [hcv]
  have he : cayley v * (∑ j ∈ Finset.range 16, (j : ℂ)*k j*cayley v^(j-1)) =
      ∑ j ∈ Finset.range 16, (j : ℂ)*k j*cayley v^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hh : (2*I)*cayley v/(((v : ℂ)+1)^2+1) *
      (∑ j ∈ Finset.range 16, (j : ℂ)*k j*cayley v^(j-1)) =
      (2*I)/(((v : ℂ)+1)^2+1) *
        (cayley v*(∑ j ∈ Finset.range 16, (j : ℂ)*k j*cayley v^(j-1))) := by ring
  rw [hh, he]
  field_simp [hD,hQ]

attribute [local irreducible] numerator cayley denominator

/-- The bounded rational slope is the actual derivative of the fixed primitive. -/
theorem hasDerivAt_primitive (v : ℝ) : HasDerivAt primitive (slope v) v := by
  have hc := hasDerivAt_cayley v
  have hh (j : ℕ) := (hc.pow j).const_mul (k j)
  have hsum := HasDerivAt.fun_sum (u := Finset.range 16) (fun j _ ↦ hh j)
  have hlin : HasDerivAt (fun v : ℝ ↦ -(v : ℂ)) (-1) v := by
    simpa using! ((hasDerivAt_id v).ofReal_comp).neg
  have he := hlin.add (hsum.div_const (denominator : ℂ))
  rw [← diskSlope_at_cayley]
  refine he.congr_deriv ?_
  unfold diskSlope
  rw [Finset.mul_sum]
  apply congrArg (fun z : ℂ ↦ -1 + z / (denominator : ℂ))
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end SPR.General.RadiusBound.RationalTest
