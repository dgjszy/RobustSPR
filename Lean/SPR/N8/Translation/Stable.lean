import SPR.N8.Translation.Box

/-!
# Stability of the entire one-sided contraction

Every member lies in the translated bounds. The seventh coefficient
retains its original positive lower bound. At zero retained width the
fixed even axis gives an actual common numerator.
-/

namespace SPR.N8.Shift

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)

/-- The translated odd cubic leading coefficients keep the seventh
ordinary interval strictly positive. -/
theorem coeff_seven_pos (hs : K.Stable) {a : ℝ[X]}
    (ha : (box K c r hc hr).Contains a) : 0 < a.coeff 7 := by
  have ht : (odd K c true).coeff 3 < 0 := by
    rw [odd_top K c hs]
    exact oddEnd_top hs true
  have h := (ha.2.2 7).1
  change -(odd K c true).coeff 3 ≤ a.coeff 7 at h
  exact (neg_pos.mpr ht).trans_le h

include hc in
theorem even_upper_le (hu : r ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (even K c r true).eval t ≤ (evenEnd K true).eval (t+c) := by
  rw [even_upper, eval_add, eval_mul, eval_C, taylor_eval, taylor_eval]
  have hp : 0 ≤ (evenWidth K).eval (t+c) := by
    rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (width_coeff_nonneg K i).1 (pow_nonneg (add_nonneg ht hc) _)
  linarith only [eval_evenEnd_sub_evenEnd K (t+c), mul_le_mul_of_nonneg_right hu hp]

/-- The two parity bounds at every squared frequency are the translated
original bounds, or a smaller interval on the even axis. -/
theorem shifted_bounds (hu : r ≤ 1) {a : ℝ[X]} (ha : (box K c r hc hr).Contains a)
    (j : Fin 7) (t : ℝ) (ht : 0 ≤ t) :
    (bandEnd K j false).eval (t+c) ≤ (bandAxis j a).eval t ∧
    (bandAxis j a).eval t ≤ (bandEnd K j true).eval (t+c) := by
  obtain ⟨he, hE, ho, hO⟩ := parityEnd_bounds ha ht
  rw [evenEnd_box, even_lower, taylor_eval] at he
  rw [evenEnd_box] at hE
  rw [oddEnd_box, odd, taylor_eval] at ho hO
  unfold bandEnd bandAxis
  split
  · exact ⟨he, hE.trans (even_upper_le hc hu t ht)⟩
  · exact ⟨ho, hO⟩

/-- All ordinary boxes on this path are strictly Hurwitz. -/
theorem stable (hs : K.Stable) (hf : ¬ K.HasSPR)
    (hl : c < firstEven hs) (hu : r ≤ 1) : (box K c r hc hr).Stable := by
  intro a ha
  exact hurwitz_of_shifted_bounds hs hf hl.le (fun h ↦ (hl.ne h).elim) ha.1 ha.2.1
    (coeff_seven_pos hc hr hs ha)
    (shifted_bounds hc hr hu ha)

/-- The zero end of the width path is strictly feasible. -/
theorem hasSPR_zero (hs : K.Stable) (hf : ¬ K.HasSPR) (hl : c < firstEven hs) :
    (box K c 0 hc le_rfl).HasSPR := by
  apply hasSPR_of_fixed_parity (stable hc le_rfl hs hf hl zero_le_one)
  left
  intro j hj
  simp [width, box, endpoint, axisCoeff, hj, even]

end
end SPR.N8.Shift
