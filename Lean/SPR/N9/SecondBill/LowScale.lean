import SPR.N9.SecondBill.Low
import SPR.N9.Radial.Degrees

/-!
# Homogeneity on the two radial charts
-/
namespace SPR.N9.SecondBill
noncomputable section

open Radial Cross.Cone Radial.Homogeneous
namespace Low

def degree (lower small : Bool) : ℕ := (if lower then 29 else 25) + if small then (if lower then 3 else 1) else 0

set_option maxHeartbeats 2000000 in
theorem rescale (lower small : Bool) (c h D i t R j : ℝ) :
    atFloor lower small (atScale c 1 h) (atScale c 1 D) (atScale c 1 i)
      (atScale c 1 t) (atScale c 1 R) (atScale c 1 j) =
    atScale c (degree lower small) (atFloor lower small h D i t R j) := by
  cases lower <;> cases small <;>
    simp only [atFloor,form,degree,Bool.false_eq_true,Bool.and_true,Bool.and_false,if_false,if_true,productNat,natProduct,
      product,power,sum,diff,Nat.reduceAdd,Nat.reduceMul]

theorem scaling (lower small : Bool) : scale (atFloor lower small) := by
  intro c hc h D i t R j he
  have ht := rescale lower small c h D i t R j
  simp only [atScale,pow_one] at ht
  rw [ht] at he
  exact nonneg_of_mul_nonneg_right he (pow_pos hc _)

end Low

end
end SPR.N9.SecondBill
