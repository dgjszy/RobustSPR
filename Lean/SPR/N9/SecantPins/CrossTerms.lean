import SPR.N9.SecantPins.CrossValues

/-!
# Bound the weak factors in the two opposite-angle readings
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def retained := 1 - (C.k-C.v)*(H C+budget C)

theorem pair_left : grow C C.c C.x < grow C C.r C.x * grow C C.s C.x := by
  have hr : 1 < grow C C.r C.x :=
    lt_add_of_pos_right _ (mul_pos (travel_pos C) (left_pos (rv C)))
  have hs : grow C C.c C.x < grow C C.s C.x :=
    add_lt_add_right (mul_lt_mul_of_pos_left
      (lt_left (C.ca.trans ((ab C).trans C.bs)) (sv C)) (travel_pos C)) _
  exact hs.trans (lt_mul_of_one_lt_left (growing C (sv C) (vx C)) hr)

theorem pair_right : retained C < fall C C.h C.x * fall C C.l C.x := by
  have he : H₀ C + eL C ≤ H C + budget C := by
    have h := paid C
    unfold debit eH at h
    linarith only [h,pos_a C,pos_r C,pos_b C,pos_p C,pos_q C]
  have hh := right_pos (vh C)
  have hl := right_pos ((vq C).trans C.ql)
  have hp := (add_pos hh hl).trans_le he
  have hm := mul_le_mul_of_nonneg_left he (travel_pos C).le
  have hg := mul_lt_mul_of_pos_right (sub_lt_sub_right C.xk C.v) hp
  have hn := mul_pos (mul_pos (travel_pos C) hh) (mul_pos (travel_pos C) hl)
  unfold retained fall
  unfold H₀ eL travel at hm
  unfold travel at hn
  linarith only [hm,hg,hn]

theorem weak_lower (ht : 0 < retained C) :
    grow C C.c C.x * retained C < frame C C.x := by
  rw [frame,mul_assoc (grow C C.r C.x * grow C C.s C.x)]
  exact (mul_lt_mul_of_pos_right (pair_left C) ht).trans
    (mul_lt_mul_of_pos_left (pair_right C)
      ((growing C (cv C) (vx C)).trans (pair_left C)))

theorem weak_upper : grow C C.c C.x * ratioD C * fall C C.j C.x <
    grow C C.c C.x * (travel C * excess C) := by
  have hj : fall C C.j C.x < 1 := sub_lt_self _ (mul_pos (travel_pos C) (right_pos (vj C)))
  have hc := growing C (cv C) (vx C)
  exact (mul_lt_of_lt_one_right (mul_pos hc (ratioD_pos C)) hj).trans
    (mul_lt_mul_of_pos_left (ratioD_upper C) hc)

end
end SPR.N9.SecantPins
