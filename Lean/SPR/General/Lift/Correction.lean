import SPR.General.Success.Axis

/-!
# Recover the original exact numerator degree

If a polynomial of degree below n is already strict at every finite
frequency, its only compactified zero row can occur at infinity.
The uniform correction works even when the degree has dropped by more than one.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

/-- No independent constraint at infinity is needed for strict synthesis. -/
theorem solved_of_finite {n : ℕ} {K : RawBox n} (hs : K.Stable) {b : ℝ[X]}
    (hd : b.natDegree ≤ n) (hb : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) :
    K.Solved := by
  rcases lt_or_eq_of_le hd with hd | hd
  case inr => exact ⟨b, hd, hb⟩
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hc := zero_pos ha (hb _ ha 0)
  apply solved_of_open_axis hs hd.le hc.le (coeff_eq_zero_of_natDegree_lt hd).symm.le
  exact fun a ha w _ ↦ (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mp (hb a ha) w

end SPR.General.WideBoxes.RawBox
