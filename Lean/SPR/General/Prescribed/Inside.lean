import SPR.General.Lift.Exception
import SPR.General.Witness.Critical

/-!
# Endpoint directions on the very same strictly excluded box

Move the two ends of each active coefficient a short distance inward.
The strict finite obstruction persists. Hence the upper direction on
one of the two readings must be blocked on the original box whenever
the order is even.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n : ℕ} {K : RawBox n}

theorem inside (hs : K.Stable) (ht : K.NegativeTests) :
    ∃ J : RawBox n, J.Inside K ∧ J.Stable ∧ J.NegativeTests := by
  obtain ⟨k, _, v, q, w, _, hw, hn⟩ := Witness.finite_tests ht
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp (Witness.open_columns v q)
    (K.lower, K.upper, w) hn
  let d (i) := min ((K.upper i - K.lower i) / 3) (ε / 2)
  have hd (i) : 0 ≤ d i := le_min (div_nonneg (sub_nonneg.mpr (K.ordered i))
    (by norm_num)) (by positivity)
  have he' (i) : d i < ε := (min_le_right ..).trans_lt (by linarith)
  let J : RawBox n := {
    lower i := K.lower i + d i
    upper i := K.upper i - d i
    positive i := add_pos_of_pos_of_nonneg (K.positive i) (hd i)
    ordered i := by
      have h : d i ≤ (K.upper i - K.lower i) / 3 := min_le_left ..
      linarith [K.ordered i] }
  have hi : J.Inside K := by
    refine ⟨fun i ↦ ⟨le_add_of_nonneg_right (hd i), sub_le_self _ (hd i)⟩, ?_⟩
    intro i h
    change K.lower i + d i < K.upper i - d i at h
    have hp : 0 < d i := lt_min (by linarith [hd i]) (by linarith)
    exact ⟨lt_add_of_pos_right _ hp, sub_lt_self _ hp⟩
  have hj : J.Stable := fun _ ha ↦ hs _ (hi.mem ha)
  have hdist : (J.lower, J.upper, w) ∈ Metric.ball (K.lower, K.upper, w) ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, he, and_true]
    constructor
    · refine (dist_pi_lt_iff he).mpr fun i ↦ ?_
      simpa [J, Real.dist_eq, abs_of_nonneg (hd i)] using he' i
    · refine (dist_pi_lt_iff he).mpr fun i ↦ ?_
      simpa [J, Real.dist_eq, sub_right_comm, abs_of_nonneg (hd i)] using he' i
  have hg : Witness.Negative J.lower J.upper v q w := hb hdist
  exact ⟨J, hi, hj, hg.tests hw hj⟩

/-- No change of the original endpoints is needed in this dichotomy. -/
theorem blocks (hs : K.Stable) (ht : K.NegativeTests) (hn : Even n) :
    K.Blocks (n + 1) ∨ K.flip.Blocks (n + 1) := by
  obtain ⟨_, hi, hj, h⟩ := inside hs ht
  exact RawBox.even_blocks hn hj (fun H ↦ Witness.not_tests hj H h) hi

end

end SPR.General.Prescribed
