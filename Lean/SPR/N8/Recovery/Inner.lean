import SPR.N8.Boundary.DividedLimit

/-!
# A stable interior box at the translation boundary

The closed limiting box itself has a zero constant endpoint. Its
midpoint contraction by one half has a positive lower constant.
Separation of the old translated bands proves strict Hurwitz stability
on this smaller box, with both parity directions still active.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (u : Run K)

/-- The closed limiting rectangle. Its lower constant vanishes. -/
def closedBox := box K u.α u.θ (firstEven_pos u.base.stable).le u.retained.1.le

/-- A strictly interior test box at the same shift. -/
def innerBox := u.closedBox.contract (1/2) (by norm_num)

theorem closed_zero : u.closedBox.lower 0 = 0 := by
  change u.A.coeff 0 = 0
  rw [coeff_zero_eq_eval_zero,u.lower_zero]

theorem closed_upper : 0 < u.closedBox.upper 0 := by
  change 0 < u.F.coeff 0
  rw [coeff_zero_eq_eval_zero]
  exact u.upper_zero

theorem closed_odd : u.closedBox.lower 1 < u.closedBox.upper 1 := by
  change (u.H false).coeff 0 < (u.H true).coeff 0
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,H,H,odd,odd,taylor_eval,taylor_eval,
    zero_add,← sub_pos,← eval_sub,oddEnd_gap]
  exact (parity_widths_pos u.base.stable u.base.failed (firstEven_pos u.base.stable)).2

theorem inner_active : u.innerBox.lower 0 < u.innerBox.upper 0 ∧
    u.innerBox.lower 1 < u.innerBox.upper 1 := by
  have h (j : Fin 8) (hj : u.closedBox.lower j < u.closedBox.upper j) :
      u.innerBox.lower j < u.innerBox.upper j := by
    rw [← sub_pos,innerBox,Box.contract_width]
    exact mul_pos (by norm_num) (sub_pos.mpr hj)
  exact ⟨h 0 (u.closed_zero.trans_lt u.closed_upper),h 1 u.closed_odd⟩

theorem subset {a : ℝ[X]} (ha : u.innerBox.Contains a) : u.closedBox.Contains a :=
  u.closedBox.contract_contains_subset (r := 1/2) (by norm_num) (by norm_num) ha

/-- Only the inner box is asserted to be stable. -/
theorem inner_stable : u.innerBox.Stable := by
  intro a ha
  have hz : 0 < a.coeff 0 := by
    apply lt_of_lt_of_le _ (ha.2.2 0).1
    simp only [innerBox,Box.contract,Box.scaleFromMidpoint,Box.midpoint,u.closed_zero]
    linarith only [u.closed_upper]
  have hb := u.subset ha
  exact hurwitz_of_shifted_bounds u.base.stable u.base.failed le_rfl (fun _ ↦ hz)
    ha.1 ha.2.1 (coeff_seven_pos _ _ u.base.stable hb)
    (shifted_bounds _ _ u.retained.2 hb)

/-- Increasing the true width cannot be hidden by passage to the boundary. -/
theorem even_gap_pos {t : ℝ} (ht : 0 ≤ t) : u.A.eval t < u.F.eval t := by
  rw [u.upper_eval]
  exact lt_add_of_pos_right _ (mul_pos u.retained.1
    (parity_widths_pos u.base.stable u.base.failed
      (add_pos_of_nonneg_of_pos ht (firstEven_pos u.base.stable))).1)

theorem odd_gap_pos {t : ℝ} (ht : 0 ≤ t) :
    (u.H false).eval t < (u.H true).eval t := by
  rw [H,H,odd,odd,taylor_eval,taylor_eval,← sub_pos,← eval_sub,oddEnd_gap]
  exact (parity_widths_pos u.base.stable u.base.failed
    (add_pos_of_nonneg_of_pos ht (firstEven_pos u.base.stable))).2

theorem poly_ne : numeratorPoly u.b ≠ 0 :=
  fun hz ↦ u.unit_axes ⟨by ext; simp [P,coeff_evenAxis,hz],by ext; simp [Q,coeff_oddAxis,hz]⟩

/-- The boundary numerator is weak throughout the strictly stable subbox. -/
theorem inner_weak (a : ℝ[X]) (ha : u.innerBox.Contains a) (w : ℝ) :
    0 ≤ ratioRe a (numeratorPoly u.b) w := by
  let t := w^2
  have ht : 0 ≤ t := sq_nonneg _
  have he := u.subset ha
  obtain ⟨hl,hh,hl',hh'⟩ := parityEnd_bounds he ht
  simp only [closedBox,evenEnd_box,oddEnd_box] at hl hh hl' hh'
  have h₁ : u.A.eval t ≤ (evenAxis a).eval t := hl
  have h₂ : (evenAxis a).eval t ≤ u.F.eval t := hh
  have h₃ : (u.H false).eval t ≤ (oddAxis a).eval t := hl'
  have h₄ : (oddAxis a).eval t ≤ (u.H true).eval t := hh'
  have h (v : Bool) :
      0 ≤ u.P.eval t * (evenAxis a).eval t + t * u.Q.eval t * (u.H v).eval t := by
    rcases le_total 0 (u.P.eval t) with hp | hp
    · exact (u.corner_nonneg v ht).1.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₁ hp) _)
    · have hx := (u.corner_nonneg v ht).2
      rw [upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hx
      exact hx.trans (add_le_add_left (mul_le_mul_of_nonpos_left h₂ hp) _)
  have hp : 0 ≤ Segment.pairing a (numeratorPoly u.b) w := by
    rw [pairing_axes]
    rcases le_total 0 (t * u.Q.eval t) with hq | hq
    · exact (h false).trans (add_le_add_right (mul_le_mul_of_nonneg_left h₃ hq) _)
    · exact (h true).trans (add_le_add_right (mul_le_mul_of_nonpos_left h₄ hq) _)
  change 0 ≤ (Segment.value (numeratorPoly u.b) (axis w) / Segment.value a (axis w)).re
  rw [axis,Segment.real_ratio]
  exact div_nonneg hp (Complex.normSq_nonneg _)

end
end SPR.N8.Shift.Run
