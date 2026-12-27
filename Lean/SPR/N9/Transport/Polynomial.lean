import SPR.General.Loss.Before
import SPR.N9.Normal.Data

/-!
# The shifted determinant has degree nine
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- At the same squared frequencies and heights, evaluate the translated
test with the required signs. Only the signs enter the extrapolation. -/
def cross (b f : ℝ[X]) (c : ℝ) :=
  (X - C c) * (evenAxis b * taylor (-c) (oddAxis f)) -
    X * (oddAxis b * taylor (-c) (evenAxis f))

theorem cross_degree {n : ℕ} {f : ℝ[X]} (c : ℝ) (hb : b.natDegree ≤ n)
    (hf : f.natDegree ≤ n) (hn : 1 ≤ n) : (cross b f c).natDegree ≤ n := by
  have h₁ := evenAxis_degree_le hb
  have h₂ := oddAxis_degree_le hb
  have h₃ := evenAxis_degree_le hf
  have h₄ := oddAxis_degree_le hf
  unfold cross
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    exact (Nat.add_le_add_left (natDegree_mul_le.trans (Nat.add_le_add h₁
      ((natDegree_taylor _ _).trans_le h₄))) 1).trans (by omega)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    exact (Nat.add_le_add_left (natDegree_mul_le.trans (Nat.add_le_add h₂
      ((natDegree_taylor _ _).trans_le h₃))) 1).trans (by omega)

theorem cross_zero {f : ℝ[X]} {c : ℝ} (hc : 0 < c)
    (hb : 0 < b.coeff 0) (hf : 0 < (oddAxis f).eval (-c)) :
    (cross b f c).eval 0 < 0 := by
  have he : 0 < (evenAxis b).eval 0 := by
    simpa only [← coeff_zero_eq_eval_zero,coeff_evenAxis,pow_zero,one_mul] using hb
  rw [cross,eval_sub,eval_mul,eval_sub,eval_X,eval_C,eval_mul,taylor_eval,zero_add,
    eval_mul,eval_X,zero_mul,sub_zero,zero_sub]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos he hf)

theorem cross_eval {a f : ℝ[X]} {t h : ℝ} (c : ℝ)
    (he : (evenAxis a).eval t = -t * (oddAxis b).eval t * h)
    (ho : (oddAxis a).eval t = (evenAxis b).eval t * h) :
    h * (cross b f c).eval t =
    (evenAxis f).eval (t-c) * (evenAxis a).eval t +
      (t-c) * (oddAxis f).eval (t-c) * (oddAxis a).eval t := by
  rw [cross,eval_sub,eval_mul,eval_sub,eval_X,eval_C,eval_mul,taylor_eval,eval_mul,eval_X,
    eval_mul,taylor_eval,he,ho]
  simp only [sub_eq_add_neg]
  ring

end
end SPR.N9.Transport

