import SPR.N9.SecantPins.Bound

/-!
# A second pole evaluation in the same true and weak coordinates
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem aπ : C.a < C.π := C.aξ.trans C.ξπ
theorem πK : C.π < C.K := (πu C).trans (uK C)
theorem πN : C.π < C.N := (πv C).trans (vN C)

theorem Hπ : 0 < (C.H false).eval C.π := by
  rw [C.Hplus]
  exact mul_pos (C.lead_pos _ _) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (πpos C) (sub_pos.mpr C.ξπ))
      (sub_neg.mpr (πK C))) (sub_neg.mpr (πN C)))

theorem earlier_odd : C.Vw.eval C.π =
    C.Vw.eval C.v * (grow C C.c C.π * fall C C.d C.π * fall C C.j C.π) := by
  rw [C.low,C.low,← grow_eq C (cv C) C.π,← fall_eq C C.vd C.π,
    ← fall_eq C (vj C) C.π]
  ring

def earlyDemand := (C.F false).eval C.v * (C.H false).eval C.π

theorem early_pos : 0 < earlyDemand C := mul_pos (Fv_pos C) (Hπ C)

theorem early_eq :
    pressure C * (fac C C.π)^2 =
      earlyDemand C * (grow C C.c C.π * fall C C.d C.π * fall C C.j C.π) := by
  have he := Band.transfer C C.π
  have hf : (C.F true).eval C.π = 0 := by simp [C.Fplus]
  rw [actual,hf,mul_zero,add_zero,earlier_odd] at he
  apply mul_left_cancel₀ C.Xpos.ne'
  unfold pressure earlyDemand
  linear_combination
    (C.H false).eval C.v * he -
    (C.H false).eval C.π * (grow C C.c C.π * fall C C.d C.π * fall C C.j C.π) *
      C.up_four.2.2

end
end SPR.N9.SecantPins
