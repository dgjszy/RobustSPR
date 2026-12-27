import SPR.N9.SecantPins.Earlier

/-!
# Pay one copy of each actual moving factor before bounding the remaining copy
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem gap_pos : 0 < C.v-C.π := sub_pos.mpr (πv C)
theorem reverse_pos {x : ℝ} (hx : C.v < x) : 0 < fall C x C.π :=
  sub_pos.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr (πv C)) (right_pos hx)).trans zero_lt_one)

theorem reverse_gt {x y : ℝ} (hx : C.v < x) (hy : x < y) :
    fall C y C.π < fall C x C.π := by
  have h : right y C.v < right x C.v :=
    one_div_lt_one_div_of_lt (sub_pos.mpr hx) (sub_lt_sub_right hy _)
  exact sub_lt_sub_left (mul_lt_mul_of_neg_left h (sub_neg.mpr (πv C))) _

theorem gp : 0 < grow C C.a C.π := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr (av C)).le
  rw [grow_eq C (av C)]
  exact sub_pos.mpr (aπ C)

theorem gr_lt {x y : ℝ} (hx : x < y) (hy : y < C.v) :
    grow C y C.π < grow C x C.π :=
  add_lt_add_right (mul_lt_mul_of_neg_left (lt_left hx hy) (sub_neg.mpr (πv C))) _

theorem drop_two :
    earlyDemand C * fall C C.k C.π <
      pressure C * grow C C.a C.π * grow C C.b C.π ^ 2 * fall C C.p C.π *
      fall C C.q C.π ^ 2 := by
  have ha := gp C
  have hc := gr_lt C C.ca (av C)
  have hk := reverse_pos C (vk C)
  have hd := reverse_gt C C.vd (C.dx.trans C.xk)
  have hp := reverse_pos C (vp C)
  have hj := reverse_gt C (vj C) C.jp
  have h₁ := mul_lt_mul_of_pos_right hc hk
  have h₂ := mul_lt_mul_of_pos_left hd (ha.trans hc)
  have h₃ := mul_lt_mul_of_pos_right (h₁.trans h₂) hp
  have h₄ := mul_lt_mul_of_pos_left hj (mul_pos (ha.trans hc) (hk.trans hd))
  have h := mul_lt_mul_of_pos_left (h₃.trans h₄) (early_pos C)
  rw [← early_eq,fac] at h
  apply lt_of_mul_lt_mul_right _ (mul_pos ha hp).le
  linarith only [h]

end
end SPR.N9.SecantPins
