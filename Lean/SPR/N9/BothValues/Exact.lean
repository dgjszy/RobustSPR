import SPR.N9.BothValues.Discount

/-!
# The price of the lower axis at the first of two contacts
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def fraction := (C.F false).eval C.v / (C.F true).eval C.v
def gap := (C.v-C.K)/(C.v-C.i)
def tilt := l C C.α * r C C.Y * r C C.O / full C
def costAtU := 1 + fraction C * ((C.v-C.u)*left C.i C.v-1) * tilt C

theorem fraction_pos : 0 < fraction C := div_pos (Fv_pos C) (Fv C)

theorem gap_pos : 0 < gap C := div_pos (sub_pos.mpr C.Kv) (sub_pos.mpr (iv C))

theorem gap_lt : gap C < 1 := (div_lt_one (sub_pos.mpr (iv C))).mpr
  (sub_lt_sub_left C.iK _)

theorem tilt_pos : 0 < tilt C :=
  div_pos (mul_pos (mul_pos (lp C (αu C)) (rp C (vY C))) (rp C (vO C))) (full_pos C)

theorem first_width :
    (E C).eval C.u = (C.F true).eval C.v * full C * costAtU C := by
  rw [even_diff,upper_move,F_at,Fmove,costAtU,tilt,fraction,F_at]
  have h := Fv C
  have hf := full_pos C
  have hi := sub_pos.mpr (iv C)
  unfold TwoPrices.left
  field_simp
  ring

theorem second_width :
    (E C).eval C.v = (C.F true).eval C.v * (1-fraction C) := by
  rw [even_diff,fraction]
  have h := Fv C
  field_simp

/-- Keep the entire excess over the upper value in the finite movement. -/
theorem exact_price :
    r C C.d * costAtU C < gap C * (1-fraction C) * (r C C.Y*r C C.O) := by
  have h := (push C).trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (full_paid C) (Wpos (Set.right_mem_Icc.mpr C.uv.le))) (sub_pos.mpr C.Kv))
  rw [first_width,second_width,show U C = saving C * r C C.d by unfold U saving; ring] at h
  rw [gap,div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr (iv C))]
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (paid C) (full_pos C)) (Fv C)).le
  linarith only [h]

end
end SPR.N9.BothValues
