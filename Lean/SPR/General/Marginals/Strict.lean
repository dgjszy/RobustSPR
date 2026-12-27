import SPR.General.Marginals.Envelope

/-!
# Increasing the common ratio resolves a critical input

At any of the four new corners, either the constant or the quadratic
coefficient is interior after rescaling to the old leading endpoint.
No old nonzero weak numerator can have a positive-frequency contact
there. A common endpoint correction then supplies an exact solution.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial RadiusBound

variable {n : ℕ} {K : RawBox n} {r : ℝ}

/-- The alternating corner rule chooses opposite endpoints at 0 and 2. -/
private theorem both_signs (hn : 3 ≤ n) (i : Fin 4) :
    (∃ j : Fin (n + 1), j ≠ Fin.last n ∧ 0 ≤ rotatedSign i j) ∧
    (∃ j : Fin (n + 1), j ≠ Fin.last n ∧ ¬ 0 ≤ rotatedSign i j) := by
  let z : Fin (n + 1) := ⟨0, by omega⟩
  let q : Fin (n + 1) := ⟨2, by omega⟩
  have hz : z ≠ Fin.last n := by simp [z, Fin.ext_iff]; omega
  have hq : q ≠ Fin.last n := by simp [q, Fin.ext_iff]; omega
  have h : 0 ≤ rotatedSign i z ↔ ¬ 0 ≤ rotatedSign i q := by
    fin_cases i <;> norm_num [z, q, rotatedSign]
  by_cases ht : 0 ≤ rotatedSign i z
  · exact ⟨⟨z, hz, ht⟩, ⟨q, hq, h.mp ht⟩⟩
  · exact ⟨⟨q, hq, not_not.mp (mt h.mpr ht)⟩, ⟨z, hz, ht⟩⟩

/-- Rescaling a physical denominator by the reciprocal of the added
factor pays for the corner whose leading endpoint has gone up. -/
private theorem corner_rescale (hn : 3 ≤ n) (hr : 1 < r) (h : K.Admissible r)
    (i : Fin 4) :
    ∃ s : ℝ, 0 < s ∧ K.Contains (C s * (K.tighten r h).corner i) ∧
      ∃ j, K.lower j < (C s * (K.tighten r h).corner i).coeff j ∧
        (C s * (K.tighten r h).corner i).coeff j < K.upper j := by
  let J := K.tighten r h
  let a := J.corner i
  have ha : J.Contains a := J.corner_contains i
  have hh (j) : a.coeff (j : Fin (n + 1)) =
      if 0 ≤ rotatedSign i j then J.lower j else J.upper j := by
    rw [show a = polynomial (J.cornerCoeffs i) from rfl, polynomial_coeff]
    rfl
  have h₀ (j) := lt_mul_of_one_lt_left (K.positive j) hr
  have h₁ (j) := lt_mul_of_one_lt_left ((K.positive j).trans_le (K.ordered j)) hr
  obtain ⟨⟨j, hj, hj'⟩, ⟨k, hk, hk'⟩⟩ := both_signs hn i
  by_cases hi : 0 ≤ rotatedSign i (Fin.last n)
  · refine ⟨1, zero_lt_one, ?_, j, ?_⟩
    · rw [map_one, one_mul]
      refine ⟨ha.1, fun d ↦ ?_⟩
      by_cases hd : d = Fin.last n
      · subst d
        rw [hh, if_pos hi]
        simpa [J, tighten] using K.ordered (Fin.last n)
      · have hb := ha.2 d
        simp only [J, tighten, if_neg hd] at hb
        exact ⟨(h₀ d).le.trans hb.1, hb.2⟩
    · rw [map_one, one_mul, hh, if_pos hj']
      simpa only [J, tighten, if_neg hj] using And.intro (h₀ j) (h.below j hj)
  · refine ⟨r⁻¹, inv_pos.mpr h.pos, ?_, k, ?_⟩
    · refine ⟨(natDegree_C_mul (inv_ne_zero h.pos.ne')).trans ha.1, fun d ↦ ?_⟩
      rw [coeff_C_mul, ← div_eq_inv_mul, le_div_iff₀ h.pos, div_le_iff₀ h.pos,
        mul_comm _ r, mul_comm (K.upper _) r]
      by_cases hd : d = Fin.last n
      · subst d
        rw [hh, if_neg hi]
        simpa only [J, tighten, if_pos rfl] using!
          And.intro (mul_le_mul_of_nonneg_left (K.ordered (Fin.last n)) h.pos.le)
            (le_refl (r * K.upper (Fin.last n)))
      · have hb := ha.2 d
        simp only [J, tighten, if_neg hd] at hb
        exact ⟨hb.1, hb.2.trans (h₁ d).le⟩
    · rw [coeff_C_mul, ← div_eq_inv_mul, lt_div_iff₀ h.pos, div_lt_iff₀ h.pos,
        mul_comm _ r, mul_comm (K.upper _) r, hh, if_neg hk']
      simpa only [J, tighten, if_neg hk] using And.intro (h.below k hk) (h₁ k)

theorem pairing_scale (s : ℝ) (a b : ℝ[X]) (w : ℝ) :
    Segment.pairing (C s * a) b w = s * Segment.pairing a b w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

/-- For a failed critical box, every strictly increased admissible ratio
restores strict solvability, with all normalized coordinate bounds fixed. -/
theorem Critical.tighten_solved (hc : K.Critical) (hs : K.Stable) (hn : 3 ≤ n)
    (hr : 1 < r) (h : K.Admissible r) : (K.tighten r h).Solved := by
  obtain ⟨b, hb, hd, hw⟩ := hc.weak
  have hnn := Witness.weak_coefficients hs hd hw
  have ht := (coeff_eq_zero_of_natDegree_lt (show b.natDegree < n + 1 by omega)).symm.le
  have hroot (w : ℝ) (hne : w ≠ 0) :=
    no_axis_root hs hc.1 (by omega) hb (hd.trans (Nat.le_succ _)) ht hw hne
  have hstrict (i : Fin 4) (w : ℝ) (hp : 0 < w) :
      0 < Segment.pairing ((K.tighten r h).corner i) b w := by
    obtain ⟨s, hs', ha, j, hl, hu⟩ := corner_rescale hn hr h i
    have hp' : 0 < Segment.pairing (C s * (K.tighten r h).corner i) b w := by
      refine (hw _ ha w).lt_of_ne fun he ↦ hroot w hp.ne' ?_
      exact zero_of_room hs (by omega) hw ha j hl hu hp.ne' he.symm
    rw [pairing_scale] at hp'
    exact pos_of_mul_pos_right hp' hs'.le
  apply solved_of_open_axis (stable_tighten hs h) hd (hnn _) (hnn _)
  intro a ha w hw'
  have hp := abs_pos.mpr (sq_pos_iff.mp hw')
  obtain ⟨i, hi, hj⟩ := quadrant b hp
  have hpos := (hstrict i _ hp).trans_le ((K.tighten r h).corner_minimizes ha hp hi hj)
  rwa [pairing_axes, sq_abs, ← pairing_axes] at hpos

end SPR.General.WideBoxes.RawBox
