import SPR.N8.Boundary.Convergence
import SPR.N8.Boundary.Nonzero

/-!
# Weak spectra on the limiting physical half-axis

The lower-even pairing loses exactly the obligatory factor X in the
formula. Nonnegativity at zero follows from continuity on the right.
The zero reading of the divided comparison therefore has the correct sign
regardless of the multiplicity of any limiting contact.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Lower-even spectrum after removal of its obligatory factor. -/
def lowerSpectrum (v : Bool) : ℝ[X] :=
  u.P * quotient u.base.stable + u.Q * u.H v

/-- Upper-even spectrum with its original physical factor on the odd part. -/
def upperSpectrum (v : Bool) : ℝ[X] :=
  u.P * u.F + X * u.Q * u.H v

/-- Quotient of the T comparison by X. -/
def dividedT (v : Bool) : ℝ[X] :=
  u.F * u.lowerSpectrum v + u.Q * u.H v * u.A

theorem factor_T (v : Bool) : u.T v = X * u.dividedT v := by
  rw [T, dividedT, lowerSpectrum, u.factor]
  ring

theorem corner_nonneg (v : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ u.P.eval t * u.A.eval t + t * u.Q.eval t * (u.H v).eval t ∧
    0 ≤ (u.upperSpectrum v).eval t := by
  have h (i : ℕ) (e : Bool) :
      0 ≤ (evenAxis (u.s i).weak).eval t * (evenEnd (u.s i).source e).eval t +
        t * (oddAxis (u.s i).weak).eval t * (oddEnd (u.s i).source v).eval t := by
    let w := (u.s i).witness
    have ha := parityCorner_mem (u.s i).source e v
    have hw := (weakReference_properties w.stable w.cert).2.2.2.1
    have hh := pairing_nonneg (w.stable _ ha) (hw _ ha) (Real.sqrt t)
    rw [pairing_axes, Real.sq_sqrt ht, evenAxis_parityCorner, oddAxis_parityCorner] at hh
    exact hh
  have hx : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t) := tendsto_const_nhds
  have hodd := (hx.mul (u.tend_odd hx)).mul (u.tend_end hx v)
  rw [upperSpectrum, eval_add, eval_mul, eval_mul, eval_mul, eval_X]
  exact ⟨ge_of_tendsto (((u.tend_even hx).mul (u.tend_lower hx)).add hodd)
    (Eventually.of_forall fun i ↦ h i false),
    ge_of_tendsto (((u.tend_even hx).mul (u.tend_upper hx)).add hodd)
      (Eventually.of_forall fun i ↦ h i true)⟩

/-- Both divided lower spectra are nonnegative on the closed half-axis,
including the translated origin. -/
theorem lower_nonneg (v : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (u.lowerSpectrum v).eval t := by
  apply ge_of_tendsto ((u.lowerSpectrum v).continuous.continuousWithinAt
    (x := t) (s := Set.Ioi t))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := ht.trans_lt (show t < x from hx)
  have hh := (u.corner_nonneg v hx'.le).1
  rw [u.factor, eval_mul, eval_X] at hh
  rw [lowerSpectrum, eval_add, eval_mul, eval_mul]
  apply nonneg_of_mul_nonneg_right _ hx'
  linear_combination hh

theorem dividedT_zero (v : Bool) : 0 ≤ (u.dividedT v).eval 0 := by
  rw [dividedT, eval_add, eval_mul, eval_mul, u.lower_zero, mul_zero, add_zero]
  exact mul_nonneg u.upper_zero.le (u.lower_nonneg v le_rfl)

theorem even_constant : 0 ≤ u.P.eval 0 := by
  have h := (u.corner_nonneg false (t := 0) le_rfl).2
  rw [upperSpectrum, eval_add, eval_mul, eval_mul, eval_mul, eval_X, zero_mul, zero_mul,
    add_zero] at h
  exact nonneg_of_mul_nonneg_left h u.upper_zero

end
end SPR.N8.Shift.Run
