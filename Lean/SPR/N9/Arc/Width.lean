import SPR.N9.Tangent.Reading

/-!
# The backward tangent of a cubic width times the middle distance
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Tangent

variable {u v d s w : ℝ} {p : ℝ[X]}

/-- The cubic coefficient is allowed to vanish, as are the three lower ones. -/
theorem cubic (hp : p.natDegree ≤ 3) (hc : ∀ i, 0 ≤ p.coeff i)
    (hu : 0 < u) (hv : u < v) (hd : d < u + v) :
    let P := (X - C d)*p
    P.eval v + (u-v) * P.derivative.eval v ≤ P.eval u := by
  have h := p.as_sum_range_C_mul_X_pow' (n := 4) (Nat.lt_succ_of_le hp)
  have H (q : ℝ[X]) (e : q = ∑ i ∈ Finset.range 4, C (p.coeff i) * X ^ i) :
      let P := (X - C d)*q
      P.eval v + (u-v) * P.derivative.eval v ≤ P.eval u := by
    have hy := hu.trans hv
    have h₂ : 0 < u+2*v-d := by linarith only [hy,hd]
    have h₃ : 0 < 3*v^2-(d-u)*(u+2*v) := by
      linarith only [mul_pos (sub_pos.mpr hv) hy,
        mul_pos (sub_pos.mpr hd) (show 0 < u + 2*v by positivity)]
    dsimp only
    rw [e]
    norm_num [Finset.sum_range_succ,derivative_mul,derivative_pow]
    linarith only [mul_nonneg (sq_nonneg (v-u)) (hc 1),
      mul_nonneg (sq_nonneg (v-u)) (mul_nonneg (hc 2) h₂.le),
      mul_nonneg (sq_nonneg (v-u)) (mul_nonneg (hc 3) h₃.le)]
  exact H p h

theorem backward (hp : p.natDegree ≤ 3) (hc : ∀ i, 0 ≤ p.coeff i)
    (hu : 0 < u) (hv : u < v) (hd : d < u + v) (he : v < d) (hpv : 0 < p.eval v)
    (h : Reading v u ((X - C d) * p) w s) : w ≤ 1+s := by
  have ht := cubic hp hc hu hv hd
  dsimp only at ht
  rw [h.tan,h.sec,← one_add_mul] at ht
  have hh : ((X - C d) * p).eval v < 0 := by
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr he) hpv
  exact le_of_not_gt fun hgt ↦ ht.not_gt (mul_lt_mul_of_neg_right hgt hh)

end
end SPR.N9.Arc

