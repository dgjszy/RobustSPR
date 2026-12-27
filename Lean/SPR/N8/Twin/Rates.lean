import SPR.N8.Twin.Contact

/-!
# Logarithmic slopes of one monic quadratic

Adding a nonnegative constant to the square or the two real factors
can only reduce the upper bound for the decrease of the slope.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Pair

def rate (A : Pair) (t : ℝ) := 2*(t-A.m)/A.val t

variable (A : Pair) {u v : ℝ}

theorem change (hu : 0 < A.val u) (hv : 0 < A.val v) :
    (A.rate u - A.rate v) * (A.val u * A.val v) =
    2 * (v - u) * ((u - A.m) * (v - A.m) - (A.p - A.m ^ 2)) := by
  unfold rate
  field_simp
  unfold val quad
  ring

theorem low (u : ℝ) : u * (u - 2 * A.m) ≤ A.val u := by
  unfold val quad
  linarith only [A.pp]

theorem before (hm : 0 ≤ A.m) (ht : A.m < u) : A.rate u ≤ 2 / (u - A.m) := by
  have hp := sub_pos.mpr ht
  rw [rate,div_le_div_iff₀ ((sq_pos_of_pos hp).trans_le (A.lower hm u)) hp]
  linarith only [A.lower hm u]

theorem left (hm : A.m < 0) (hu : 0 < u) : A.rate u ≤ 1 / u + 1 / (u - A.m) := by
  have ha : 0 < u-2*A.m := by linarith only [hu,hm]
  have he : A.rate u ≤ 1/u+1/(u-2*A.m) := by
    apply le_trans (div_le_div_of_nonneg_left (by linarith only [hu,hm])
      (mul_pos hu ha) (A.low u))
    field_simp
    linarith
  exact he.trans (add_le_add_right
    (one_div_le_one_div_of_le (by linarith only [hu,hm]) (by linarith only [hm])) _)

theorem drop (hm : 0 ≤ A.m) (ht : A.m < u) (h : u < v) :
    A.rate u - A.rate v ≤ 2 * (v - u) / ((u - A.m) * (v - A.m)) := by
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (ht.trans h)
  have ht₁ := A.lower hm u
  have ht₂ := A.lower hm v
  have hu := (sq_pos_of_pos hp).trans_le ht₁
  have hv := (sq_pos_of_pos hq).trans_le ht₂
  have hz := mul_pos two_pos (sub_pos.mpr h)
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  rw [A.change hu hv,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hp hq)]
  have hf := mul_le_mul ht₁ ht₂ (sq_nonneg _) hu.le
  linarith only [mul_le_mul_of_nonneg_left hf hz.le,
    mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr (A.bound hm))) (mul_pos hp hq).le]

theorem drop_left (hm : A.m < 0) (hu : 0 < u) (h : u < v) :
    A.rate u - A.rate v ≤ (v - u) * (1 / (u * v) + 1 / ((u - A.m) * (v - A.m))) := by
  have hv := hu.trans h
  have ha : 0 < u-2*A.m := by linarith only [hu,hm]
  have hb : 0 < v-2*A.m := by linarith only [hv,hm]
  have hc := (mul_pos hu ha).trans_le (A.low u)
  have hd := (mul_pos hv hb).trans_le (A.low v)
  have hz := sub_pos.mpr h
  have ht : 1/((u-2*A.m)*(v-2*A.m)) ≤ 1/((u-A.m)*(v-A.m)) := by
    have hp : 0 < u-A.m := by linarith only [hu,hm]
    have hq : 0 < v-A.m := by linarith only [hv,hm]
    exact one_div_le_one_div_of_le (mul_pos hp hq)
      (mul_le_mul (by linarith only [hm]) (by linarith only [hm]) hq.le ha.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right ht _) hz.le)
  have hf := mul_le_mul (A.low u) (A.low v) (mul_pos hv hb).le hc.le
  apply le_of_mul_le_mul_right _ (mul_pos hc hd)
  rw [A.change hc hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by positivity))
  field_simp
  linarith only [A.pp]

theorem remote (h : u < v) (hm : v < A.m) (hv : 0 < v) :
    A.rate u - A.rate v ≤ (v - u) * (-A.rate u) * (1 / (A.m - v)) := by
  have hp := hv.trans hm
  have ha := sub_pos.mpr hm
  have hb := sub_pos.mpr (h.trans hm)
  have hu := (sq_pos_of_ne_zero (sub_ne_zero.mpr (h.trans hm).ne)).trans_le (A.lower hp.le u)
  have ht := (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.ne)).trans_le (A.lower hp.le v)
  apply le_of_mul_le_mul_right _ (mul_pos hu ht)
  rw [A.change hu ht,rate]
  field_simp
  have hz := sub_pos.mpr h
  linarith only [mul_nonneg (mul_nonneg hz.le ha.le) (sub_nonneg.mpr (A.bound hp.le)),
    mul_le_mul_of_nonneg_left (A.lower hp.le v) (mul_pos hz hb).le]

end Pair

end
end SPR.N8.Twin
