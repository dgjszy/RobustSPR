import SPR.N9.Bow.Multiply

/-!
# A quadratic and one positive exterior pole
-/
namespace SPR.N9.Bow
noncomputable section

open Polynomial Set Filter
open scoped Topology
variable {a x y v : ℝ} {F G : ℝ → ℝ}

variable {R : ℝ[X]} {q l : ℝ}

def weighted (R : ℝ[X]) (q l t : ℝ) := (q-t)*R.eval t/(l-t)

theorem expand (hd : R.natDegree ≤ 2) (t : ℝ) :
    R.eval t = R.coeff 0 + R.coeff 1*t + R.coeff 2*t^2 := by
  rw [eval_eq_sum_range' (show R.natDegree < 3 from by omega)]
  simp [Finset.sum_range_succ]

theorem split (hd : R.natDegree ≤ 2) (ht : x < l) :
    weighted R q l x = R.eval x +
      (q-l)*(R.eval l/(l-x)-(R.coeff 1+R.coeff 2*(x+l))) := by
  rw [weighted,expand hd x,expand hd l]
  have hn := sub_pos.mpr ht
  field_simp
  ring

def sec (R : ℝ[X]) (q l a x : ℝ) :=
  R.coeff 1 + R.coeff 2*(a+x) + (q-l)*(R.eval l/((l-a)*(l-x))-R.coeff 2)

theorem chord (hd : R.natDegree ≤ 2) (ha : a < l) (hx : x < l) :
    weighted R q l x - weighted R q l a = (x-a)*sec R q l a x := by
  rw [split hd hx,split hd ha,expand hd x,expand hd a]
  have ht := sub_pos.mpr ha
  have hu := sub_pos.mpr hx
  unfold sec
  field_simp
  ring

theorem chord_lt (ht : 0 < R.coeff 2) (hl : 0 ≤ R.eval l) (hq : l < q)
    (hx : x ≤ y) (ha : a < x) (hy : y < l) :
    sec R q l a x < sec R q l x y := by
  unfold sec
  refine add_lt_add_of_lt_of_le (add_lt_add_right
    (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ha hx) ht) _) ?_
  have h := sub_pos.mpr hy
  have k := sub_pos.mpr (hx.trans_lt hy)
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hq).le
  refine sub_le_sub ?_ le_rfl
  exact div_le_div_of_nonneg_left hl (mul_pos k h) (by
    rw [mul_comm (l-x)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (ha.le.trans hx) _) k.le)

end
end SPR.N9.Bow
