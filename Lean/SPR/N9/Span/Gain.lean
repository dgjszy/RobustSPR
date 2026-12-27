import SPR.N9.Span.Ratio
import SPR.N9.Prism.Fee
import SPR.N9.Gain.Amplify

/-!
# The price exceeds the late distance even with two quartic widths
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open Gain

theorem pay_lines : L.line L.d * L.pay L.c < L.line L.c * L.pay L.d := by
  have hr := L.ratio_d.2.trans L.ratio_c
  have hs : L.earlyRatio L.d * L.cost L.c < L.earlyRatio L.c * L.cost L.d :=
    (mul_lt_mul_of_pos_left L.cost_lt L.ratio_d.1).trans (mul_lt_mul_of_pos_right hr L.cost_d)
  apply (mul_lt_mul_iff_left₀ (mul_pos L.cost_c L.cost_d)).mp
  calc
    _ = L.A * (L.earlyRatio L.d * L.cost L.c) * (L.pay L.c * L.pay L.d) := by
      linear_combination L.pay L.c * L.cost L.c * L.d_read
    _ < L.A * (L.earlyRatio L.c * L.cost L.d) * (L.pay L.c * L.pay L.d) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs L.A_pos) (mul_pos L.pay_c L.pay_d)
    _ = _ := by linear_combination - L.pay L.d * L.cost L.d * L.c_read

theorem crossing :
    Crossing (Gain.pair L.h L.l L.y L.c) (Gain.pair L.γ L.ζ L.y L.c)
      (Gain.pair L.h L.l L.y L.d) (Gain.pair L.γ L.ζ L.y L.d)
      (L.x - L.c) (L.d - L.c) := by
  refine ⟨sub_pos.mpr L.cd,sub_lt_sub_right L.dx _,pair_pos L.dh L.hy L.yl,
    pair_pos L.dγ L.γy L.yζ,Gain.drop L.hy L.yl L.cd L.dy,Gain.drop L.γy L.yζ L.cd L.dy,?_⟩
  rw [sub_sub_sub_cancel_right]
  exact (mul_lt_mul_iff_right₀ L.intercept_pos).mp L.pay_lines

theorem Ygain :
    ((L.x-L.c) + Real.sqrt ((L.x-L.c)*(L.x-L.d))) ^ 2 < L.pay L.c * (L.x-L.c) := by
  have h := L.crossing.gain
  rw [sub_sub_sub_cancel_right] at h
  rw [pay,div_mul_cancel₀ _ (sub_pos.mpr L.cx).ne']
  exact h

theorem price_gain : L.pay L.c < L.cost L.c := by
  have h₁ : 1 < (L.c-L.r)/(L.c-L.a) :=
    (one_lt_div (sub_pos.mpr L.ac)).mpr (sub_lt_sub_left L.ra _)
  have h₂ : L.line L.c < L.A * L.earlyRatio L.c :=
    L.intercept_eq.trans_lt (lt_mul_of_one_lt_right L.A_pos (h₁.trans L.ratio_c))
  apply (mul_lt_mul_iff_left₀ L.intercept_pos).mp
  change L.pay L.c * L.line L.c < L.cost L.c * L.line L.c
  rw [L.c_read,mul_comm (L.pay L.c)]
  exact mul_lt_mul_of_pos_right h₂ L.pay_c

/-- The gain is homogeneous in the squared frequency variable. -/
theorem gain :
    ((L.x - L.c) + Real.sqrt ((L.x - L.c) * (L.x - L.d))) ^ 2 <
      L.cost L.c * (L.x - L.c) :=
  L.Ygain.trans (mul_lt_mul_of_pos_right L.price_gain (sub_pos.mpr L.cx))

theorem explicit_cost :
    L.cost L.c = (L.c-L.a)*(L.c-L.b)^2*(L.x-L.c) /
      ((L.c-L.α)*(L.u-L.c)*(L.v-L.c)) := by
  have h₁ := sub_pos.mpr L.cu
  have h₂ := sub_pos.mpr L.cv
  have h₃ := sub_pos.mpr L.αc
  rw [cost,anchor,← neg_sub L.u L.c,← neg_sub L.v L.c,neg_mul_neg]
  field_simp

theorem explicit_d :
    L.cost L.d = (L.d-L.a)*(L.d-L.b)^2*(L.x-L.d) /
      ((L.d-L.α)*(L.d-L.u)*(L.d-L.v)) := by
  have h₁ := sub_pos.mpr L.ud
  have h₂ := sub_pos.mpr L.vd
  have h₃ := sub_pos.mpr L.αd
  rw [cost,anchor]
  field_simp


theorem last_cost : L.ζ - L.c < L.cost L.c :=
  (Prism.reserve L.cd L.dh L.hx L.xγ L.γy L.yl L.yζ (α := L.pay L.c) (β := L.pay L.d)
    rfl rfl L.pay_c ((mul_lt_mul_iff_right₀ L.intercept_pos).mp L.pay_lines)).trans L.price_gain

end
end SPR.N9.Span.Layout

