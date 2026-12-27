import SPR.N9.BothValues.Opposite

/-!
# Cancel both the fifth-band location and the weak root
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def D := right C.k C.v
def weakH := right C.h C.v
def S := left C.i C.v
def weakD := right C.d C.v

theorem Dpos : 0 < D C := right_pos (vk C)
theorem Spos : 0 < S C := left_pos (iv C)
theorem pk : P C < D C := across C (vk C) (C.kn.trans C.ny)
theorem hk : weakH C < D C := across C (vk C) C.kh
theorem ok : right C.O C.v < D C := (o_lt C).trans (pk C)
theorem tk : travel C * D C < 1 := sub_pos.mp (fa C C.xk)

theorem protected_h :
    f C C.n * (D C-weakH C) < f C C.h * (D C-P C) := by
  have hh : right C.n C.v < weakH C := across C (vh C) C.hn
  have hn : P C < right C.n C.v := across C (vn C) C.ny
  have hf := fa C (xh C)
  have he := mul_pos (sub_pos.mpr hh) (sub_pos.mpr (tk C))
  unfold f fall
  unfold travel weakH at he
  unfold f fall at hf
  unfold weakH
  linarith only [he,mul_pos hf (sub_pos.mpr hn)]

theorem protected_o :
    g C C.π * (D C-right C.O C.v) < f C C.O * (D C+B C) := by
  have h := mul_pos (add_pos (core_pos C) (right_pos (vO C))) (sub_pos.mpr (tk C))
  unfold f g grow fall B
  unfold travel B at h
  linarith only [h]

theorem travel_upper : ratioD C < travel C * (weakD C-D C) := by
  have h := tk C
  unfold ratioD fall travel weakD
  unfold travel at h
  linarith only [h]

theorem lower :
    ratio C * S C * ((D C-weakH C)*(D C-right C.O C.v)) <
      (weakD C-D C) * ((D C-P C)*(D C+B C)) := by
  have h₁ : travel C * S C < g C C.i := lt_add_of_pos_left _ one_pos
  have h₂ := mul_lt_mul_of_pos_of_nonneg' (protected_h C) (protected_o C).le
    (mul_pos (ga C (πv C)) (sub_pos.mpr (ok C)))
    (mul_pos (fa C (xh C)) (sub_pos.mpr (pk C))).le
  have h₃ := mul_lt_mul_of_pos_of_nonneg' h₁ h₂.le
    (mul_pos (mul_pos (fa C (C.xk.trans C.kn)) (sub_pos.mpr (hk C)))
      (mul_pos (ga C (πv C)) (sub_pos.mpr (ok C)))) (ga C (iv C)).le
  have hn := mul_pos (fa C (C.xk.trans C.kn)) (ga C (πv C))
  have hh := mul_pos (sub_pos.mpr (pk C)) (add_pos (Dpos C) (core_pos C))
  apply lt_of_mul_lt_mul_left _ (mul_pos (travel_pos C) hn).le
  linarith only [mul_lt_mul_of_pos_left h₃ (ratio_pos C),mul_lt_mul_of_pos_right
    (by_five C) hh,mul_lt_mul_of_pos_right (travel_upper C) (mul_pos hn hh)]

end
end SPR.N9.BothValues
