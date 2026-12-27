import SPR.N8.Central.Price

/-!
# Clearing the two endpoint estimates

Keep the same denominator for the slope and both prices. The extra factor
d in the second estimate accounts for the improved first summand.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

namespace Layout

variable (A : Layout)

def basic := (A.d-A.e)^2*((A.d-A.s)/(A.d-A.u))

theorem basic_pos : 0 < A.basic :=
  mul_pos (pow_pos (sub_pos.mpr A.ed) 2) (div_pos (sub_pos.mpr A.sd) (sub_pos.mpr A.ud))

theorem diagonal (hh : A.s - A.b ≤ A.a - A.e) :
    A.budget ≤ A.basic + A.rate * (A.e ^ 2 * A.s * A.d / A.u ^ 2) ∧
    A.budget ≤ A.basic * (1 + A.u / A.d) + A.rate * (A.e ^ 2 * A.s / A.u) := by
  have h₁ := A.ap
  have h₂ := A.bp
  have h₃ := A.up
  have h₄ := A.dp
  have h₅ := A.den_pos
  have h₆ := sub_pos.mpr A.ud
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _
      (show 0 < (A.d-A.u)*A.u^2*A.a*A.b*A.denom by positivity)
    convert (A.signs hh).1 using 1
    unfold budget basic rate lam
    field_simp
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _
      (show 0 < A.d*(A.d-A.u)*A.u*A.a*A.b*A.denom by positivity)
    convert (A.signs hh).2 using 1
    unfold budget basic rate lam
    field_simp
    ring

/-- The lower bound valid in the first regime, including i = v. -/
theorem high (hh : A.s - A.b ≤ A.a - A.e) {i : ℝ} (hiv : i ≤ A.v) (hi : A.v ^ 2 ≤ A.d * i) :
    A.budget ≤ A.price A.e i := by
  refine (A.diagonal hh).1.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ A.rate_pos.le))
  · unfold part
    rw [← sq]
    exact le_mul_of_one_le_right A.basic_pos.le
      ((one_le_div (sub_pos.mpr A.vd)).mpr (sub_le_sub_left hiv _))
  · have h₁ := A.up
    have h₂ := A.vp
    have h₃ := A.sp
    have h₄ := A.dp
    unfold deposit
    field_simp
    convert mul_le_mul_of_nonneg_left hi (show 0 ≤ A.e^2 by positivity) using 1
    ring

/-- With i = u the complementary regime improves the first term. -/
theorem low (hh : A.s - A.b ≤ A.a - A.e) (hi : A.d * A.u < A.v ^ 2) :
    A.budget ≤ A.price A.e A.u := by
  refine (A.diagonal hh).2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ A.rate_pos.le))
  · unfold part
    rw [← sq]
    apply mul_le_mul_of_nonneg_left _ A.basic_pos.le
    have h₁ := A.dp
    have h₂ := sub_pos.mpr A.vd
    field_simp
    linarith only [hi,mul_pos h₂ (sub_pos.mpr A.uv)]
  · have h₁ := A.up
    have h₂ := A.vp
    have h₃ := A.sp
    unfold deposit
    field_simp
    have ht := pow_le_pow_left₀ A.vp.le A.vd.le 2
    convert mul_le_mul_of_nonneg_left ht (show 0 ≤ A.e^2 by positivity) using 1

end Layout

end
end SPR.N8.Central
