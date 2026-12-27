import SPR.N8.Early.Exclusion

/-!
# Descent of a quadratic residual propagates to the early pair

For a quadratic R with positive constant, the sign of the chord
of R(t)/t is determined by the endpoint product. The local derivative
at an earlier point is strictly negative, so a nonnegative R cannot
vanish there. This gives the normalized early tangent comparison.
-/

namespace SPR.N8.Chord

open Polynomial Set Filter Early
open scoped Topology

noncomputable section

variable {R : ℝ[X]} (hd : R.natDegree ≤ 2)

include hd

theorem quadratic_eval (t : ℝ) :
    R.eval t = R.coeff 2 * t^2 + R.coeff 1 * t + R.eval 0 := by
  rw [eval_eq_sum_range' (show R.natDegree < 3 by omega), ← coeff_zero_eq_eval_zero]
  simp [Finset.sum_range_succ]
  ring

theorem quadratic_derivative (t : ℝ) :
    R.derivative.eval t = 2 * R.coeff 2 * t + R.coeff 1 := by
  have hh := R.natDegree_derivative_le
  rw [eval_eq_sum_range' (show R.derivative.natDegree < 2 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  ring

private theorem tangent_negative (h : Ray R) {a x y : ℝ}
    (ha : 0 < a) (hax : a < x) (hxy : x < y) (hdec : R.eval y * x < R.eval x * y) :
    0 < R.eval a ∧ 0 < R.eval a - a * R.derivative.eval a := by
  rw [quadratic_eval hd y,quadratic_eval hd x] at hdec
  have hx : R.coeff 2 * (x*y) < R.eval 0 := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hxy).le
    linarith only [hdec]
  have hs : R.coeff 2 * a^2 < R.eval 0 := by
    rcases le_or_gt (R.coeff 2) 0 with hn | hp
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)).trans_lt h.zero
    · refine lt_trans (mul_lt_mul_of_pos_left ?_ hp) hx
      rw [sq]
      exact (mul_lt_mul_of_pos_right hax ha).trans
        (mul_lt_mul_of_pos_left (hax.trans hxy) (ha.trans hax))
  have ht : 0 < R.eval a - a * R.derivative.eval a := by
    rw [quadratic_eval hd a, quadratic_derivative hd a]
    linarith only [hs]
  refine ⟨lt_of_le_of_ne (h.nonneg a ha.le) ?_,ht⟩
  intro hz
  have hm : IsLocalMin (fun t ↦ R.eval t) a := by
    filter_upwards [Ioi_mem_nhds ha] with t hh
    rw [← hz]
    exact h.nonneg t hh.le
  rw [← hz, hm.hasDerivAt_eq_zero (R.hasDerivAt a), mul_zero,sub_zero] at ht
  exact lt_irrefl _ ht

theorem quadratic_residual (h : Ray R) {a b x y k : ℝ}
    (ha : 0 < a) (hab : a < b) (hax : a < x) (hxy : x < y)
    (hdec : R.eval y * x < R.eval x * y) (hk : 0 < k) :
    ∃ j, Residual a b (fun t ↦ R.eval t / (k*t)) j := by
  obtain ⟨hp,ht⟩ := tangent_negative hd h ha hax hxy hdec
  let j := (R.eval a - a * R.derivative.eval a) / (a * R.eval a)
  have hb := ha.trans hab
  refine ⟨j,by positivity,div_nonneg ht.le (mul_pos ha hp).le,?_,?_⟩
  · have hf : HasDerivAt (fun t ↦ k*t) (k*1) a := (hasDerivAt_id a).const_mul k
    convert (R.hasDerivAt a).div hf (mul_pos hk ha).ne' using 1
    dsimp only [j]
    field_simp
    ring
  · have he : R.eval b / (k*b) / (R.eval a / (k*a)) - (1-(b-a)*j) =
        R.eval 0 * (b-a)^2 / (a*b*R.eval a) := by
      dsimp only [j]
      field_simp
      rw [quadratic_eval hd a,quadratic_eval hd b,quadratic_derivative hd a]
      ring
    apply sub_pos.mp
    rw [he]
    exact div_pos (mul_pos h.zero (sq_pos_of_pos (sub_pos.mpr hab))) (by positivity)

end
end SPR.N8.Chord
