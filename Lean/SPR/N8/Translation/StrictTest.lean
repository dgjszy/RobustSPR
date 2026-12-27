import SPR.N8.Translation.Stable

/-!
# The transported strict test

A strict numerator of actual degree eight is itself Hurwitz and has positive
leading coefficient. Its odd axis is therefore strictly positive at every
nonpositive argument. Transport the test back through the squared-frequency
translation, retaining the exact correction term in the real pairing.
-/

namespace SPR.N8.Shift

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- A strict frequency solution has no zeros on the closed right half-plane. -/
theorem strict_test_hurwitz {a b : ℝ[X]} (ha : a.Monic) (hd : a.natDegree = 8)
    (hs : IsHurwitz a) (hb : b.natDegree = 8) (hw : ∀ w, 0 < ratioRe a b w) :
    IsHurwitz b ∧ 0 < b.leadingCoeff := by
  have hn : b ≠ 0 := by rintro rfl; simp at hb
  have hweak := fun w ↦ (hw w).le
  refine ⟨?_, (weak_numerator_degree ha hd hs hb.le hn hweak).1⟩
  intro z hz
  have hv : Segment.value b z = 0 := by simpa [IsRoot, Segment.value, eval_map] using hz
  by_contra! h
  have hpos : 0 < (Segment.value b z / Segment.value a z).re := by
    rcases h.eq_or_lt with he | hp
    · have heq : z = Complex.I * (z.im : ℂ) := by
        apply Complex.ext
        · simp [he.symm]
        · simp
      rw [heq]
      exact hw z.im
    · exact weak_ratio_interior ha hd hs hb.le hn hweak hp
  simp [hv] at hpos

/-- In particular the odd block is positive at the shifted-back origin. -/
theorem strict_odd_pos {a b : ℝ[X]} (ha : a.Monic) (hd : a.natDegree = 8)
    (hs : IsHurwitz a) (hb : b.natDegree = 8) (hw : ∀ w, 0 < ratioRe a b w)
    {c : ℝ} (hc : 0 ≤ c) : 0 < (oddAxis b).eval (-c) := by
  obtain ⟨hh, hl⟩ := strict_test_hurwitz ha hd hs hb hw
  have hpos (j : ℕ) (hj : j ≤ 8) :=
    Hurwitz.hurwitz_coeff_pos hh hl j (hj.trans_eq hb.symm)
  rw [eval_oddAxis_eight hb.le]
  have h₁ := hpos 1 (by decide)
  have h₃ := hpos 3 (by decide)
  have h₅ := hpos 5 (by decide)
  have h₇ := hpos 7 (by decide)
  rw [mul_neg, sub_neg_eq_add, neg_sq, show (-c)^3 = -(c^3) by ring, mul_neg, sub_neg_eq_add]
  positivity

/-- Original-degree polynomial obtained by translating back each parity block separately. -/
def pull (c : ℝ) (b : ℝ[X]) : ℝ[X] :=
  assemble (taylor (-c) (evenAxis b)) (taylor (-c) (oddAxis b))

theorem pull_degree {b : ℝ[X]} (hb : b.natDegree ≤ 8) (c : ℝ) :
    (pull c b).natDegree ≤ 8 := by
  apply degree_assemble_le_eight
  · rw [natDegree_taylor]
    exact evenAxis_degree_le hb
  · rw [natDegree_taylor]
    exact oddAxis_degree_le hb

/-- Identity on the original chosen corner, with no free scale change. -/
theorem pull_pairing (K : Box 8) {c : ℝ} (hc : 0 ≤ c) (e o : Bool)
    (b : ℝ[X]) (w : ℝ) (hw : c < w ^ 2) :
    Segment.pairing (parityCorner (box K c 1 hc zero_le_one) e o) b (Real.sqrt (w ^ 2-c)) =
    Segment.pairing (parityCorner K e o) (pull c b) w -
      c * ((oddAxis (parityCorner K e o)).eval (w ^ 2) *
        (taylor (-c) (oddAxis b)).eval (w ^ 2)) := by
  rw [pairing_axes, pairing_axes, Real.sq_sqrt (sub_nonneg.mpr hw.le), pull,
    evenAxis_assemble', oddAxis_assemble', evenAxis_parityCorner, oddAxis_parityCorner,
    evenAxis_parityCorner, oddAxis_parityCorner, evenEnd_box, oddEnd_box, even_one, odd,
    taylor_eval, taylor_eval, taylor_eval, taylor_eval, sub_add_cancel, ← sub_eq_add_neg]
  ring

end
end SPR.N8.Shift
