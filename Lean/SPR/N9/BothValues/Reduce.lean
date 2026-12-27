import SPR.N9.BothValues.Exact

/-!
# Separating the middle weak root from the first true pole above it
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


private theorem reduce {A c g s w u k y o : ℝ}
    (ha : 0 < A) (hc : 0 < c) (hc' : c < 1) (hg : 0 < g)
    (hs : 1 < w*s) (hw : 0 < w) (hu : k < u) (hy : 0 < y) (hk : y < k)
    (ho : 0 < o)
    (h : (1+w*u)*(1+A*(w*s-1)*g) < c*(1-A)*((1+w*y)*(1+w*o))) :
    (u-k)/c < (1+w*k)*(o-A*s*min 1 g) := by
  have hp := mul_pos hw ho
  have hj : w*s*min 1 g ≤ (1+w*o)+(w*s-1)*g := by
    linarith only [hp,min_le_left 1 g,mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) g)
      (sub_nonneg.mpr hs.le)]
  have hx : 1+w*k ≤ 1+w*u := by gcongr
  have hz : 0 < 1+w*k := by have := hy.trans hk; positivity
  have h1 : c*(1+w*k) < 1+w*u := (mul_lt_of_lt_one_left hz hc').trans_le hx
  have h2 := mul_lt_mul_of_pos_right h1 (mul_pos (mul_pos ha (sub_pos.mpr hs)) hg)
  have hl : 0 < 1-A := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (1+w*y)*(1+w*o) by positivity)
    rw [mul_assoc c] at h
    exact pos_of_mul_pos_right ((mul_pos (hz.trans_le hx)
      (add_pos zero_lt_one (mul_pos (mul_pos ha (sub_pos.mpr hs)) hg))).trans h) hc.le
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hk.le hw.le) (1:ℝ))
    (add_pos zero_lt_one hp).le) (mul_pos hc hl).le
  rw [div_lt_iff₀ hc]
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith only [h,h2,h3,mul_le_mul_of_nonneg_left hj (mul_pos (mul_pos hc hz) ha).le,
    mul_lt_of_lt_one_left hz hc']

theorem across {a b : ℝ} (ha : C.v < a) (hb : a < b) :
    right b C.v < right a C.v :=
  one_div_lt_one_div_of_lt (sub_pos.mpr ha) (sub_lt_sub_right hb _)

theorem past_i : 1 < (C.v-C.u)*left C.i C.v := by
  rw [TwoPrices.left,← mul_div_assoc,mul_one,lt_div_iff₀ (sub_pos.mpr (iv C)),one_mul]
  exact sub_lt_sub_left C.ui _

theorem before_π : (C.v-C.u)*left C.π C.v < 1 := by
  rw [TwoPrices.left,← mul_div_assoc,mul_one,div_lt_one (sub_pos.mpr (πv C))]
  exact sub_lt_sub_left (πu C) _

/-- Upper estimate after cancellation, before excluding small inclinations. -/
theorem tilted_price :
    (right C.d C.v-right C.k C.v)/gap C <
      (1+(C.v-C.u)*right C.k C.v) *
        (right C.O C.v-fraction C*left C.i C.v*min 1 (tilt C)) := by
  apply reduce (fraction_pos C) (gap_pos C) (gap_lt C) (tilt_pos C) (past_i C)
    (sub_pos.mpr C.uv) (across C C.vd (C.dx.trans C.xk)) (right_pos (vY C))
    (across C (C.vd.trans (C.dx.trans C.xk)) C.kY) (right_pos (vO C))
  have h := exact_price C
  unfold r fall costAtU at h
  rw [← neg_sub C.v C.u,neg_mul,neg_mul,neg_mul,sub_neg_eq_add,sub_neg_eq_add,
    sub_neg_eq_add] at h
  exact h

end
end SPR.N9.BothValues
