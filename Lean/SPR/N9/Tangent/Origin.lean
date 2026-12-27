import SPR.N9.Tangent.Price

/-!
# Division by the common origin on a double-end realization

Both neighboring spectra use the same cubic. All divisions here are
polynomial identities and do not change the height or the support.
-/

namespace SPR.N9.Tangent

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {P Q : ℝ[X]} {x : ℝ}

theorem eval_origin (he : P = X * Q) (hx : 0 < x) (hz : P.eval x = 0) : Q.eval x = 0 := by
  rw [he,eval_mul,eval_X] at hz
  exact (mul_eq_zero.mp hz).resolve_left hx.ne'

theorem cut (R : Realization K b d) (he : d.chart.zero) (ht : d.chart.top) (u v : Bool) :
    ∃ Q, face K b false u v = X * Q ∧ Sheet Q 7 := by
  have hz : (face K b false u v).eval 0 = 0 := by
    simp only [face,eval_add,eval_mul,block_zero (R.missing_zero.mp he),zero_mul,zero_add]
  exact Sheet.divide_origin (short_sheet R.ref u v (R.missing_top.mp ht)) hz

theorem axis (R : Realization K b d) (he : d.chart.zero) :
    ∃ f, block b false = X * (-f) ∧ f.natDegree ≤ 3 ∧
      f.eval (R.w 3) = 0 ∧ f.eval (R.w 5) = 0 ∧ f.eval (R.w 7) = 0 := by
  have hz := block_zero (R.missing_zero.mp he) false
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hz
  rw [map_zero,sub_zero] at hg
  have hd := R.degree8
  have hm : (block b false).natDegree ≤ 4 := evenAxis_degree_le R.ref.degree
  have hn : g.natDegree ≤ 3 := by
    by_cases ht : g = 0
    · simp [ht]
    rw [hg,natDegree_mul X_ne_zero ht,natDegree_X] at hm
    omega
  have hex : R.phase.origin.toNat ≤ 1 := by cases R.phase.origin <;> decide
  refine ⟨-g, by rwa [neg_neg], by rwa [natDegree_neg], ?_,?_,?_⟩
  · rw [eval_neg,neg_eq_zero]
    exact eval_origin hg (R.w_pos (by omega) (by omega)) (R.w_even 1 (by omega))
  · rw [eval_neg,neg_eq_zero]
    exact eval_origin hg (R.w_pos (by omega) (by omega)) (R.w_even 2 (by omega))
  rw [eval_neg,neg_eq_zero]
  exact eval_origin hg (R.w_pos (by omega) (by omega)) (R.w_even 3 (by omega))

theorem adjacent {f : ℝ[X]} (ha : block b false = X * (-f))
    (hq : face K b false false true = X * Q) :
    face K b false true true = X * (Q - f * Loss.width K false) := by
  rw [mul_sub,← hq]
  simp only [face,ha,Loss.width]
  ring

end SPR.N9.Tangent
