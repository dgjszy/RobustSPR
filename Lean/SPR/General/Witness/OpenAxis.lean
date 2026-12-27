import SPR.General.Lift.SparseInterior
import SPR.General.Lift.Correction
import SPR.General.Lift.Margins
import SPR.General.WideBoxes.ParityBlocks

/-!
# Strictly negative rational tests with frozen positions

A failed box can be enlarged only in its moving coordinates to
exclude every nonzero weak numerator of degree at most n. Every
strictly negative test can be taken at a positive rational frequency
and at one of four physical corners, even when the leader moves.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial RadiusBound Set

variable {n : ℕ} {K : RawBox n}

/-- Strict separation of every nonzero polynomial, with no sign restriction. -/
def NegativeTests (K : RawBox n) : Prop :=
  ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ n →
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing a b w < 0

/-- The enlargement never opens a frozen coordinate. -/
theorem outer_negative (hn : 1 ≤ n) (hs : K.Stable) (hf : ¬ K.Solved) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ K.lower i < K.upper i) ∧
      J.NegativeTests := by
  obtain ⟨J, hj, hi, hw⟩ := sparse_outer hs
  refine ⟨J, hj, hw, fun b hb hd ↦ ?_⟩
  by_contra! hno
  have ht := coeff_eq_zero_of_natDegree_lt (show b.natDegree < n + 1 by omega)
  let c := polynomial K.lower
  have hc : K.Contains c := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hd' : b.natDegree ≤ n + 1 := hd.trans (Nat.le_succ _)
  obtain ⟨δ, _, hp⟩ := repair_high hd' hc (fun a ha ↦ hno a (hi.mem ha))
    (fun _ ha _ hne ↦ hi.strict hs hf hn hb hd' ht.symm.le hno ha hne)
  apply hf
  apply solved_of_finite hs (b := b + C δ * c)
  · exact (natDegree_add_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans hc.1.le))
  · exact fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr (hp a ha)

theorem quadrant (b : ℝ[X]) {w : ℝ} (hw : 0 < w) :
    ∃ i : Fin 4, 0 ≤ (rotatedValue b i w).re ∧ 0 ≤ (rotatedValue b i w).im := by
  let z (i) := rotatedValue b i w
  have rot (i : ℕ) :
      (z i).re = -(w * (z (i+1)).im) ∧ (z i).im = w * (z (i+1)).re := by
    unfold z
    rw [rotated_next hw.ne' b i]
    simp [axis, Complex.mul_re, Complex.mul_im]
  have next (i : ℕ) (hi : (z i).re ≤ 0) (hj : 0 ≤ (z i).im) :
      0 ≤ (z (i+1)).re ∧ 0 ≤ (z (i+1)).im :=
    ⟨nonneg_of_mul_nonneg_right (hj.trans_eq (rot i).2) hw,
      nonneg_of_mul_nonneg_right (neg_nonpos.mp ((rot i).1.symm.trans_le hi)) hw⟩
  have down (i : ℕ) (hi : (z i).im ≤ 0) : (z (i+1)).re ≤ 0 :=
    nonpos_of_mul_nonpos_right ((rot i).2.symm.trans_le hi) hw
  rcases le_total 0 (z 0).im with h | h
  · rcases le_total 0 (z 0).re with h' | h'
    · exact ⟨0, h', h⟩
    · exact ⟨1, next 0 h' h⟩
  · rcases le_total 0 (z 1).im with h' | h'
    · exact ⟨2, next 1 (down 0 h) h'⟩
    · have h₂ := nonneg_of_mul_nonneg_right
        (neg_nonpos.mp ((rot 1).1.symm.trans_le (down 0 h))) hw
      exact ⟨3, next 2 (down 1 h') h₂⟩

/-- All nonzero real frequencies and the origin can be recovered by
continuity from positive rational tests on four fixed sources. -/
theorem rational_corner {a b : ℝ[X]} (ha : K.Contains a) {w : ℝ}
    (h : Segment.pairing a b w < 0) :
    ∃ i : Fin 4, ∃ q : ℚ, 0 < q ∧ Segment.pairing (K.corner i) b q < 0 := by
  have hc : Continuous (Segment.pairing a b) := by
    change Continuous (fun w ↦ Segment.pairing a b w)
    simp_rw [pairing_axes]
    fun_prop
  have hop := isOpen_lt hc (continuous_const (y := (0 : ℝ)))
  have habs : Segment.pairing a b |w| < 0 := by
    rwa [pairing_axes, sq_abs, ← pairing_axes]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop _ habs
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (show |w| < |w| + r by linarith)
  have hq' := (abs_nonneg w).trans_lt hq
  have hneg : Segment.pairing a b q < 0 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  obtain ⟨i, hi, hj⟩ := quadrant b hq'
  exact ⟨i, q, by exact_mod_cast hq', (K.corner_minimizes ha hq' hi hj).trans_lt hneg⟩

end SPR.General.WideBoxes.RawBox
