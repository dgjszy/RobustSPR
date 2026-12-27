import SPR.N9.BothValues.Fifth

/-!
# A price comparison free of both inner contact coordinates
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem dimension : gap C * left C.K C.v = S C := by
  have h := sub_pos.mpr C.Kv
  have hi := sub_pos.mpr (iv C)
  unfold gap S TwoPrices.left
  field_simp

def debitF := fraction C * S C
def residualF := right C.O C.v - debitF C

theorem residual_pos : 0 < residualF C := by
  have hh := tiny C
  rw [min_eq_left (keep C),mul_one] at hh
  exact sub_pos.mpr hh

theorem cancel_root :
    ratio C * left C.K C.v * ((D C-weakH C)*(D C-right C.O C.v)) <
    (1+(C.v-C.u)*D C) * residualF C * ((D C-P C)*(D C+B C)) := by
  have h : weakD C-D C < (1+(C.v-C.u)*D C)*residualF C*gap C :=
    (div_lt_iff₀ (gap_pos C)).mp (horizontal C)
  have hh := mul_pos (sub_pos.mpr (pk C)) (add_pos (Dpos C) (core_pos C))
  have he := (lower C).trans (mul_lt_mul_of_pos_right h hh)
  rw [← dimension] at he
  apply lt_of_mul_lt_mul_left _ (gap_pos C).le
  linarith only [he]

theorem cancel_left :
    ratio C * left C.K C.v * ((D C-weakH C)*(D C-right C.O C.v)) * B C <
    residualF C * (D C-P C) * (D C+B C)^2 := by
  have h : (1+(C.v-C.u)*D C)*B C < D C+B C := by
    have h' : (C.v-C.u)*B C < 1 := before_π C
    linarith only [mul_lt_mul_of_pos_left h' (Dpos C)]
  have hh := mul_pos (mul_pos (residual_pos C) (sub_pos.mpr (pk C)))
    (add_pos (Dpos C) (core_pos C))
  linarith only [mul_lt_mul_of_pos_right (cancel_root C) (core_pos C),
    mul_lt_mul_of_pos_right h hh]

theorem paired :
    D C * rise C C.η * ((D C-weakH C)*(D C-right C.O C.v)) * B C <
    residualF C * (D C-P C) * (D C+B C)^2 * rise C C.π := by
  have h : D C * rise C C.η < ratio C * left C.K C.v * rise C C.π := credit C
  have hp := mul_pos (mul_pos (sub_pos.mpr (hk C)) (sub_pos.mpr (ok C))) (core_pos C)
  linarith only [mul_lt_mul_of_pos_right h hp,mul_lt_mul_of_pos_right (cancel_left C)
    (rise_pos C (πpos C) (πv C))]

end
end SPR.N9.BothValues
