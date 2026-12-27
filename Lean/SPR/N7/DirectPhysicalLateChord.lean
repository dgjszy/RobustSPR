import SPR.N7.DirectPhysicalChartAlgebra
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A decreasing secant to the last reference pole

The actual first two reference parameters fix the slope at the
second pole. Its remaining numerator is linear and its denominator
is the same quadratic obtained from the two actual sheets.
-/

namespace SPR.N7

open Set

/-- The positive quadratic denominator at the two-sheet late frequency. -/
noncomputable def directLateDen (u v w t : ℝ) : ℝ :=
  t ^ 2 + (u * v * w - (u + v + w)) * t + 2 * (1 + u * v + v * w + u * w)

/-- The numerator of the derivative of the nonconstant part of the secant. -/
noncomputable def directLateChordDerivative (u v w t : ℝ) : ℝ :=
  let A := u * w - 1
  let B := 2 * (u + w)
  A * directLateDen u v w t - (A * t + B) * (2 * t + (u * v * w - (u + v + w)))

/-- The flattened two-sheet denominator is exactly this quadratic. -/
theorem directLateDen_flat (u v w t : ℝ) :
    directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) t =
      directLateDen u v w t := by
  unfold directFlatC₀ directFlatR directFlatD₀ directLateDen
  ring

/-- At any genuine reference pole, the two flat expressions have
the reciprocal parameter as their exact ratio. -/
theorem directFlat_pole_ratio {u v w : ℝ} (hv : v ≠ 0) :
    let y := v - v⁻¹
    directFlatP₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) y =
      directLateDen u v w y / v := by
  unfold directFlatP₀ directFlatR directFlatD₀ directLateDen
  dsimp only
  field_simp [hv]
  ring

/-- The true secant direction reduces to one rational function
whose derivative admits a uniform strict sign on the late interval. -/
theorem directFlat_late_secant {u v w t : ℝ} (hv : v ≠ 0)
    (ht : t ≠ v - v⁻¹) (hC : directLateDen u v w t ≠ 0) :
    (directFlatP₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) t /
        directLateDen u v w t - v⁻¹) / (t - (v - v⁻¹)) =
      -1 + v * (((u * w - 1) * t + 2 * (u + w)) / directLateDen u v w t) := by
  unfold directFlatP₀ directFlatR directFlatD₀
  apply (div_eq_iff (sub_ne_zero.mpr ht)).mpr
  field_simp [hv, hC]
  unfold directLateDen
  ring

/-- On the late interval the exact quadratic denominator cannot vanish. -/
theorem directLateDen_pos {u v w t : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hN : u + v < w - w⁻¹) (hzt : w - w⁻¹ ≤ t)
    (htE : t ≤ u + v + w + u * v * w) :
    0 < directLateDen u v w t := by
  let z := w - w⁻¹
  let E := u + v + w + u * v * w
  have hEz : 0 < E - z := by
    have hi := inv_pos.mpr hw
    have hp : 0 < u * v * w := by positivity
    unfold E z
    linarith only [hi, hu, hv, hp]
  have hz : directLateDen u v w z = (E - z) * (w + w⁻¹) := by
    unfold directLateDen E z
    field_simp [hw.ne']
    ring
  have hdiff : directLateDen u v w t =
      directLateDen u v w z + (t - z) *
        ((t - z) + z - (u + v) + u * v * w - w⁻¹) := by
    unfold directLateDen z
    ring
  have hp : 0 ≤ (t - z) * ((t - z) + z - (u + v) + u * v * w) := by
    apply mul_nonneg (sub_nonneg.mpr hzt)
    have hp : 0 < u * v * w := by positivity
    change u + v < z at hN
    linarith only [hzt, hN, hp]
  have hΔ : 0 ≤ (E - t) * w⁻¹ := mul_nonneg (sub_nonneg.mpr htE) (inv_nonneg.mpr hw.le)
  nlinarith only [hdiff, hz, hp, hΔ, mul_pos hEz hw]

private theorem directLateChord_at_left {u v w : ℝ} (hw : w ≠ 0) :
    directLateChordDerivative u v w (w - w⁻¹) =
      (w ^ 2 + 1) * (u * w + 1) * (2 * u - (w - w⁻¹)) / w := by
  unfold directLateChordDerivative directLateDen
  dsimp only
  field_simp [hw]
  ring

private theorem directLateChord_at_right (u v w : ℝ) :
    directLateChordDerivative u v w (u + v + w + u * v * w) =
      -(u * w + 1) * ((u * v * w) ^ 2 + 2 * u ^ 2 * v * w + u ^ 2 +
        2 * u * v * w ^ 2 + 2 * u * v + (w ^ 2 - v ^ 2) + 2 * v * w + 2) := by
  unfold directLateChordDerivative directLateDen
  ring

/-- The exact rational secant is strictly decreasing up to the
common upper cutoff. The increasing-curvature case uses both endpoints. -/
theorem directLateChord_derivative_neg {u v w t : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hN : u + v < w - w⁻¹) (hzt : w - w⁻¹ ≤ t)
    (htE : t ≤ u + v + w + u * v * w) :
    directLateChordDerivative u v w t < 0 := by
  let z := w - w⁻¹
  let E := u + v + w + u * v * w
  let K := directLateChordDerivative u v w
  let A := u * w - 1
  have hv := hu.trans huv
  have hw := hv.trans hvw

  have hzu : 2 * u < z := by
    change u + v < z at hN
    linarith only [huv, hN]
  have hz : K z < 0 := by
    unfold K z
    rw [directLateChord_at_left hw.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hzu)) hw
  by_cases hA : 0 ≤ A
  · have hh : K t = K z - (t - z) *
        (2 * (w ^ 2 + 1) * (u * w + 1) / w + A * (t - z)) := by
      unfold K z A directLateChordDerivative directLateDen
      dsimp only
      field_simp [hw.ne']
      ring
    rw [show directLateChordDerivative u v w t = K t from rfl, hh]
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hzt)
      (add_nonneg (by positivity) (mul_nonneg hA (sub_nonneg.mpr hzt))))).trans_lt hz
  · have hE : K E < 0 := by
      have hsq := (sq_lt_sq₀ hv.le hw.le).mpr hvw
      have hp : 0 < (u * v * w) ^ 2 + 2 * u ^ 2 * v * w + u ^ 2 +
          2 * u * v * w ^ 2 + 2 * u * v + (w ^ 2 - v ^ 2) + 2 * v * w + 2 := by
        positivity
      exact (directLateChord_at_right u v w).trans_lt
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hp)
    have hEz : 0 < E - z := by
      have hi := inv_pos.mpr hw
      have hp : 0 < u * v * w := by positivity
      unfold E z
      linarith only [hi, hu, hv, hp]
    have he : (E - z) * K t = (E - t) * K z + (t - z) * K E +
        (E - z) * A * (t - z) * (E - t) := by
      unfold K A directLateChordDerivative directLateDen
      ring
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htE) hz.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzt) hE.le
    have h₃ := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hEz.le (le_of_not_ge hA))
      (mul_nonneg (sub_nonneg.mpr hzt) (sub_nonneg.mpr htE))
    change K t < 0
    apply neg_of_mul_neg_right (a := E - z) _ hEz.le
    by_cases ht : t < E
    · have h₁' := mul_neg_of_pos_of_neg (sub_pos.mpr ht) hz
      nlinarith only [he, h₁', h₂, h₃]
    · have ht' : z < t := by linarith only [hEz, le_of_not_gt ht]
      have h₂' := mul_neg_of_pos_of_neg (sub_pos.mpr ht') hE
      nlinarith only [he, h₁, h₂', h₃]

end SPR.N7
