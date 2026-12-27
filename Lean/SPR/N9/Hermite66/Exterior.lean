import SPR.N9.Hermite66.Difference

/-!
# Two exterior Hermite bounds for the 3366 pattern
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

variable {E R : ℝ[X]} {r z l : ℝ}
    (hr : r ≤ L.u) (hz : z ≤ L.v) (hl : L.p ≤ l) (hE : Width E)
    (h : L.Fits (E*(X-C r)*(X-C z)) R l)
include hr hz hl hE h

/-- Upper bound with the full distance to the second contact retained. -/
theorem upper : R.eval L.v ≤
    (l-L.v) * (L.p-L.h) / (L.p-L.v) *
      ((L.h-r)*(L.h-z)*E.eval L.h / (L.h*(L.h-L.u)^2*(L.h-L.v))) := by
  have hu := L.combined false false (by simp) hr hz hE
  have hv := L.combined false true (by simp) hr hz hE
  have hp := add_pos L.Hpos L.cpos
  have hm := add_nonneg (mul_nonneg (mul_pos hp L.bp).le hu)
    (mul_nonneg (sub_nonneg.mpr hl) hv)
  rw [L.difference h] at hm
  have h₀ := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm L.factor_pos)
  simp only [Bool.false_eq_true,if_false,eval_mul,eval_sub,eval_C,eval_X] at h₀
  rw [show L.p-L.h = L.c by unfold p; ring,
    show L.p-L.v = L.H+L.c by unfold p H; ring,
    show L.h*(L.h-L.u)^2*(L.h-L.v) = L.price by unfold price H U; ring,
    div_mul_div_comm,le_div_iff₀ (mul_pos hp L.price_pos)]
  linarith only [h₀]

/-- Strict even at the limiting ratio 7/5. -/
theorem negative (hs : 5*(L.p-L.v) ≤ 7*(L.h-L.v)) : R.eval L.v < 0 := by
  have hw : 5*L.c ≤ 2*L.H := by unfold H; unfold p at hs; linarith only [hs]
  have hp := add_pos L.Hpos L.cpos
  have hm := add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos hp L.bp) (L.strict_width hr hz hE hw))
    (mul_nonneg (sub_nonneg.mpr hl) (L.combined true true (fun _ => hw) hr hz hE))
  rw [L.difference h,if_pos rfl,mul_zero] at hm
  have hn := sub_pos.mp (pos_of_mul_pos_right hm L.factor_pos.le)
  exact neg_of_mul_neg_right hn (mul_pos hp L.price_pos).le

end Window

end
end SPR.N9.Hermite66
