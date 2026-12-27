import SPR.N9.Transport.Enclosure
import SPR.N9.Transport.Polynomial

/-!
# Signs at every original positive contact and the true first root
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

variable (R : Realization K b d)

theorem live_pos (h : d.chart = .positive) (i : Fin 10) : d.chart.live i := by
  rw [h]
  rfl

theorem first_below (h : d.chart = .positive) (i : Fin 10) :
    start R.ref < R.t i := by
  have hs : level false 0 ≤ d.source 0 := by
    rw [Pattern.source,h,if_pos (by decide : Chart.positive.up 0 = true)]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hl := R.after (live_pos h 0) false 0 hs
  have ht : StrictMono R.t := fun i j h' ↦ R.order (live_pos h i) (live_pos h j) h'
  exact ((least R.ref _ _ _).trans_lt hl).trans_le (ht.monotone (Fin.zero_le i))

theorem sign_height {i : Fin 10} (hi : d.chart.live i) {z : ℝ}
    (hh : 0 ≤ (R.support.row i).height * z) :
    0 ≤ (if d.chart = .positive then 1 else (-1 : ℝ)) * (-1)^i.val * z := by
  have hu := (R.support.row i).height_pos (R.inside hi)
  have hn := (R.support.row i).height_ne (R.inside hi)
  have hc := (R.mode.up_iff i).trans hu.symm
  rcases Nat.mod_two_eq_zero_or_one i.val with he|he
  · rw [(Nat.even_iff.mpr he).neg_one_pow]
    by_cases hp : d.chart = .positive
    · have hm := hc.mp (by simp [Chart.up,he,hp])
      simpa [hp] using nonneg_of_mul_nonneg_right hh hm
    have hm : (R.support.row i).height < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun ht ↦ by simpa [Chart.up,he,hp] using hc.mpr ht)) hn
    simpa [hp] using nonpos_of_mul_nonneg_right hh hm
  rw [(Nat.odd_iff.mpr he).neg_one_pow]
  by_cases hp : d.chart = .positive
  · have hm : (R.support.row i).height < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun ht ↦ by simpa [Chart.up,he,hp] using hc.mpr ht)) hn
    simpa [hp] using nonpos_of_mul_nonneg_right hh hm
  have hm := hc.mp (by simp [Chart.up,he,hp])
  simpa [hp] using nonneg_of_mul_nonneg_right hh hm

theorem odd_positive {n : ℕ} {J : Box n} {f : ℝ[X]} (H : Reference J f)
    {c : ℝ} (hc : 0 ≤ c) : 0 < (oddAxis f).eval (-c) := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro i _
    rw [coeff_oddAxis,mul_right_comm,← mul_pow,neg_one_mul,neg_neg]
    have hi : 0 ≤ f.coeff (2*i + 1) := by
      rcases le_or_gt (2*i + 1) f.natDegree with h|h
      · exact (H.coeff_pos (by omega) h).le
      rw [coeff_eq_zero_of_natDegree_lt h]
    exact mul_nonneg (pow_nonneg hc i) hi
  exact ⟨0,Finset.mem_range.mpr (by omega),by simpa [coeff_oddAxis] using H.inner_pos.1⟩

end
end SPR.N9.Transport

