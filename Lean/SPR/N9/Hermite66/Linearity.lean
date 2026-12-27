import SPR.N9.Hermite66.Read

/-!
# A linear functional on numerator polynomials
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

variable (s t : Bool)

theorem val_add (W Z : ℝ[X]) (x : ℝ) :
    L.val (W+Z) x = L.val W x + L.val Z x := by
  simp only [val,eval_add]
  rw [mul_add,add_mul]

theorem slope_add (W Z : ℝ[X]) (x : ℝ) :
    L.slope (W+Z) x = L.slope W x + L.slope Z x := by
  simp only [slope,map_add,eval_add]
  ring

theorem val_scale (W : ℝ[X]) (d x : ℝ) :
    L.val (C d*W) x = d*L.val W x := by
  simp only [val,eval_mul,eval_C]
  ring

theorem slope_scale (W : ℝ[X]) (d x : ℝ) :
    L.slope (C d*W) x = d*L.slope W x := by
  simp only [slope,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
  ring

set_option maxHeartbeats 1500000 in
def testMap : ℝ[X] →ₗ[ℝ] ℝ where
  toFun := L.residual s t
  map_add' W Z := by
    cases s <;> cases t <;>
      simp only [residual,L.val_add,L.slope_add,eval_add,Bool.false_eq_true,if_false,if_true] <;>
      generalize L.denom L.a * (L.H+L.a)^2 = A <;>
      generalize L.denom L.c * (L.H+L.c)^2 = B <;>
      generalize L.H*L.U^2*L.h = M <;>
      generalize L.H+L.c = V <;>
      ring
  map_smul' d W := by
    rw [← C_mul',RingHom.id_apply,smul_eq_mul]
    cases s <;> cases t <;>
      simp only [residual,L.val_scale,L.slope_scale,eval_mul,eval_C,
        Bool.false_eq_true,if_false,if_true] <;>
      generalize L.denom L.a * (L.H+L.a)^2 = A <;>
      generalize L.denom L.c * (L.H+L.c)^2 = B <;>
      generalize L.H*L.U^2*L.h = M <;>
      generalize L.H+L.c = V <;>
      ring

end Window

end
end SPR.N9.Hermite66
