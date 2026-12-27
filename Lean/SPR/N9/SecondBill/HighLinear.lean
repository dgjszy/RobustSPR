import SPR.N9.SecondBill.HighArea
import SPR.N9.SecondBill.Blend

/-!
# Upper comparison on the full area ray
-/
namespace SPR.N9.SecondBill
noncomputable section

open Radial Cross.Cone
namespace High

theorem linear (l : Bool) (h D i t R j r s A B : ℝ) :
    form l h D i t R j (blend r s A 1) (blend r s B 0) =
      blend r s (form l h D i t R j A B) (form l h D i t R j 1 0) := by
  simp only [form,Blend.left,Blend.right,Blend.sum,Blend.diff]

theorem up (l : Bool) {h D i t R j : ℝ} (P : Radius h D i t R j)
    (hn : 0 ≤ form l 1 (D/h) (i/h) (t/h) (R/h) (j/h) 1 0) :
    0 ≤ form l h D i t R j 1 0 := by
  have hh := P.hh
  have ha := scale_area l h 1 (D/h) (i/h) (t/h) (R/h) (j/h) 1 0
  simp only [Homogeneous.atScale,pow_one,mul_one,mul_div_cancel₀ _ hh.ne',mul_zero] at ha
  have hx := linear l h D i t R j 0 (h^2) 1 0
  simp only [blend,zero_mul,zero_add,mul_zero,mul_one] at hx
  rw [ha] at hx
  exact nonneg_of_mul_nonneg_right
    (hx ▸ mul_nonneg (pow_pos hh (degree l false)).le hn :
      0 ≤ h^2 * form l h D i t R j 1 0) (sq_pos_of_pos hh)

end High

end
end SPR.N9.SecondBill
