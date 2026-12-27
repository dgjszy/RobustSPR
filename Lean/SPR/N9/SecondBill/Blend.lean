import SPR.N9.Radial.Chart

/-!
# Linear interpolation in area coordinates
-/
namespace SPR.N9.SecondBill
noncomputable section

/-- Linear combination of homogeneous numerator pairs. -/
def blend (r s a b : ℝ) := r*a+s*b

namespace Blend
variable (r s a b x y : ℝ)

theorem left : x * blend r s a b = blend r s (x*a) (x*b) := by unfold blend; ring
theorem right : blend r s a b * x = blend r s (a*x) (b*x) := by unfold blend; ring
theorem sum : blend r s a b + blend r s x y = blend r s (a+x) (b+y) := by unfold blend; ring
theorem diff : blend r s a b - blend r s x y = blend r s (a-x) (b-y) := by unfold blend; ring

/-- A nonnegative affine expression at A/B, with nonnegative slope,
is nonnegative on the entire closed ray. -/
theorem ray (f : ℝ → ℝ → ℝ)
    (he : ∀ r s A B : ℝ, f (blend r s A 1) (blend r s B 0) = blend r s (f A B) (f 1 0))
    {A B F : ℝ} (hb : 0 < B) (h : 0 ≤ f A B) (hu : 0 ≤ f 1 0)
    (hf : A / B ≤ F) : 0 ≤ f F 1 := by
  let d := F-A/B
  have hn := he (1/B) d A B
  rw [show blend (1/B) d A 1 = F by unfold blend d; ring,
    show blend (1/B) d B 0 = 1 by unfold blend; field_simp; ring] at hn
  rw [hn]
  exact add_nonneg (mul_nonneg (by positivity) h) (mul_nonneg (sub_nonneg.mpr hf) hu)

end Blend

end
end SPR.N9.SecondBill
