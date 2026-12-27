import SPR.N9.SecondBill.LowScale

/-!
# Scaling both area coordinates with the lower gain
-/
namespace SPR.N9.SecondBill
noncomputable section

open Radial Cross.Cone Radial.Homogeneous
namespace Low

set_option maxHeartbeats 3000000 in
theorem scale_area (lower : Bool) (c h D i t R j A B : ℝ) :
    form lower (atScale c 1 h) (atScale c 1 D) (atScale c 1 i)
      (atScale c 1 t) (atScale c 1 R) (atScale c 1 j) (atScale c 2 A) (atScale c 0 B) =
    atScale c (degree lower false) (form lower h D i t R j A B) := by
  cases lower <;>
    simp only [form,degree,Bool.false_eq_true,if_false,if_true,productNat,natProduct,
      product,power,sum,diff,Nat.reduceAdd,Nat.reduceMul]

end Low

end
end SPR.N9.SecondBill
