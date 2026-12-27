import SPR.N8.Orientation.Axes

/-!
# Endpoints and full spectra in either direction

At a positive physical coordinate the reversed spectrum is the original
spectrum multiplied by the eighth reciprocal power. At zero the actual
coefficient of the weak numerator is used instead. In particular, a
missing opposite endpoint lowers the degree bound to seven.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

namespace View

/-- Loss at the starting end of the oriented half-axis. -/
def startLoss (k : PhaseChart) (d : Bool) := if d then k.dropTop else k.offset

/-- Loss at the opposite end. -/
def finishLoss (k : PhaseChart) (d : Bool) := if d then k.offset else k.dropTop

theorem spectrum_physical (K : Box 8) {b : ℝ[X]} (hb : b.natDegree ≤ 8)
    (d e o : Bool) {t : ℝ} (ht : 0 < t) :
    (spectrum K b d e o).eval (coord d t) =
      (if d then t⁻¹^8 else 1) *
        Segment.pairing (parityCorner K e (swap d o)) b (Real.sqrt t) := by
  have he : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hb
  have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb
  rw [pairing_axes, Real.sq_sqrt ht.le, evenAxis_parityCorner, oddAxis_parityCorner]
  cases d
  · simp [spectrum, ev, E, H, od, coord]
  · simp only [spectrum, ev, E, H, od, coord, ↓reduceIte, eval_add, eval_mul, eval_X,
      eval_neg, reflected he ht, reflected ho ht, reflected (end_degree K e).1 ht,
      reflected (end_degree K (swap true o)).2 ht]
    field_simp

theorem E_zero {K : Box 8} (hs : K.Stable) (d e : Bool) : 0 < (E K d e).eval 0 := by
  cases d
  · exact evenEnd_at_zero_pos hs _
  · simp only [E,ev,↓reduceIte,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,
      evenEnd_top,zero_lt_one]

end View

namespace Witness

open View

variable {K : Box 8} (w : Witness K)

/-- The actual unit weak polynomial before any reversal. -/
abbrev poly := numeratorPoly w.cert.weak

theorem degree : w.poly.natDegree + w.chart.dropTop = 8 := by
  obtain ⟨_,hd,hl,_⟩ := weakReference_properties w.stable w.cert
  rw [w.actual.right]
  rcases hd with hd | hd
  · have ht : w.poly.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide))
    rw [if_pos ht, hd]
  · have ht : w.poly.coeff 8 ≠ 0 := by rw [← hd, coeff_natDegree]; exact hl.ne'
    rw [if_neg ht, hd]

theorem positive_at_start (d : Bool) (h : startLoss w.chart d = 0) :
    0 < (ev d (evenAxis w.poly)).eval 0 := by
  cases d
  · have hn : w.poly.coeff 0 ≠ 0 := by
      intro hz
      change w.chart.offset = 0 at h
      rw [w.actual.left, if_pos hz] at h
      contradiction
    have ha := parityCorner_mem K false false
    have hw := (weakReference_properties w.stable w.cert).2.2.2.1
    have hx := pairing_nonneg (w.stable _ ha) (hw _ ha) 0
    rw [pairing_axes, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul, add_zero,
      evenAxis_parityCorner] at hx
    have ht : (evenAxis w.poly).eval 0 ≠ 0 := by
      simpa [← coeff_zero_eq_eval_zero,coeff_evenAxis] using hn
    exact lt_of_le_of_ne
      (nonneg_of_mul_nonneg_left hx (evenEnd_at_zero_pos w.stable _)) ht.symm
  · have hd := w.degree
    change w.chart.dropTop = 0 at h
    rw [h,add_zero] at hd
    have hp : 0 < w.poly.coeff 8 := by
      rw [← hd, coeff_natDegree]
      exact (weakReference_properties w.stable w.cert).2.2.1
    simpa [ev,← coeff_zero_eq_eval_zero,coeff_reflect,coeff_evenAxis,
      show (-1 : ℝ)^4 = 1 by norm_num] using hp

theorem spectrum_zero (d e o : Bool) (h : startLoss w.chart d = 0) :
    0 < (spectrum K w.poly d e o).eval 0 := by
  simp only [View.spectrum,eval_add,eval_mul,eval_X,zero_mul,add_zero]
  exact mul_pos (w.positive_at_start d h) (E_zero w.stable d e)

theorem spectrum_nonneg (d e o : Bool) (x : ℝ) (hx : 0 < x) :
    0 ≤ (spectrum K w.poly d e o).eval x := by
  have ha := parityCorner_mem K e (swap d o)
  have h := (weakReference_properties w.stable w.cert).2.2.2.1
  have hh := spectrum_physical K (natDegree_numeratorPoly_le w.cert.weak)
    d e o (coord_pos d hx)
  rw [coord_coord] at hh
  rw [hh]
  exact mul_nonneg (by split <;> positivity)
    (pairing_nonneg (w.stable _ ha) (h _ ha) _)

theorem even_degree_drop (d : Bool) (h : finishLoss w.chart d = 1) :
    (ev d (evenAxis w.poly)).natDegree ≤ 3 := by
  have he : (evenAxis w.poly).natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
  have hz : (ev d (evenAxis w.poly)).coeff 4 = 0 := by
    cases d
    · change w.chart.dropTop = 1 at h
      rw [w.actual.right] at h
      split at h
      · rename_i h₀
        simp [ev,coeff_evenAxis,poly,h₀]
      · contradiction
    · change w.chart.offset = 1 at h
      rw [w.actual.left] at h
      split at h
      · rename_i h₀
        simp [ev,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_evenAxis,poly,h₀]
      · contradiction
  have hd := ev_degree d he
  by_contra! h'
  have hh : (ev d (evenAxis w.poly)).natDegree = 4 := by omega
  rw [← hh,coeff_natDegree,leadingCoeff_eq_zero] at hz
  simp [hz] at hh

theorem spectrum_degree (d e o : Bool) :
    (spectrum K w.poly d e o).natDegree + finishLoss w.chart d ≤ 8 := by
  have h₁ : (ev d (evenAxis w.poly)).natDegree ≤ 4 :=
    ev_degree _ (evenAxis_degree_le (natDegree_numeratorPoly_le _))
  have h₂ : (E K d e).natDegree ≤ 4 := ev_degree _ (end_degree K _).1
  have h₃ : (od d (oddAxis w.poly)).natDegree ≤ 3 :=
    od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  have h₄ := H_degree K d o
  have hm := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add natDegree_X.le h₃)) h₄)
  have hl := natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)
  have h : finishLoss w.chart d ≤ 1 := by cases d <;> cases w.chart <;> decide
  have hp : (ev d (evenAxis w.poly) * E K d e).natDegree + finishLoss w.chart d ≤ 8 := by
    by_cases hh : finishLoss w.chart d = 1
    · have hd := natDegree_mul_le.trans (Nat.add_le_add (w.even_degree_drop d hh) h₂)
      omega
    · omega
  unfold View.spectrum
  exact (Nat.add_le_add_right (natDegree_add_le _ _) _).trans (by omega)

end Witness
end
end SPR.N8
