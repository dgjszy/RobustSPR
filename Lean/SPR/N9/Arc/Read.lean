import SPR.N9.Arc.Short

/-!
# Signs and normalizations for readings from v back to u
-/

namespace SPR.N9.Arc

noncomputable section

open Tangent Polynomial Normal Ratio

def left (u v t : ℝ) := (v-u)/(v-t)
def right (u v t : ℝ) := (v-u)/(t-v)

variable {u v τ c y x : ℝ}

theorem left_lt (h : τ < u) (g : u < v) : left u v τ < 1 := by
  rw [left,div_lt_one (sub_pos.mpr (h.trans g))]
  exact sub_lt_sub_left h _

theorem rpos (h : u < v) (g : v < y) : 0 < right u v y :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr g)

theorem rlt (h : u < v) (g : v < x) (f : x < y) : right u v y < right u v x :=
  div_lt_div_of_pos_left (sub_pos.mpr h) (sub_pos.mpr g) (sub_lt_sub_right f _)

theorem before (h : τ < v) :
    Reading v u (X - C τ) (1 - left u v τ) (-(left u v τ)) := by
  have he := Reading.linear (y := u) h.ne'
  rw [← neg_sub v τ,← neg_sub v u,neg_div_neg_eq] at he
  exact he

theorem after (h : v < y) :
    Reading v u (X - C y) (1 + right u v y) (right u v y) := by
  have he := Reading.linear (y := u) h.ne
  rw [← neg_sub v u,neg_div,neg_neg,sub_neg_eq_add] at he
  exact he

theorem at_X (h : 0 < v) : Reading v u X (1 - left u v 0) (-(left u v 0)) := by
  simpa using (before (u := u) h)

theorem front (ht : 0 < τ) (hc : τ < c) (hu : c < u) (hv : u < v) (hy : v < y)
    (he : τ * y < c ^ 2) : 0 < left u v 0 + left u v c - 2 * left u v τ := by
  have h₀ := ht.trans hc
  have h₁ := hu.trans hv
  have hp := h₀.trans h₁
  have hd := sub_pos.mpr h₁
  have hf := sub_pos.mpr (hc.trans h₁)
  have hh : τ*(2*v-c) < c*v := by
    have ha : τ*v < c^2 := (mul_lt_mul_of_pos_left hy ht).trans he
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_lt_mul_of_pos_right ha (add_pos hp hd),mul_nonneg h₀.le (sq_nonneg (v-c))]
  unfold left
  rw [sub_zero]
  field_simp
  linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr hv)]


end
end SPR.N9.Arc

