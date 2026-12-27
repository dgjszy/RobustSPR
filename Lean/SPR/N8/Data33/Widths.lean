import SPR.N8.Data33.Order

/-!
# Ordinary coefficients and three evaluations of a width
-/

namespace SPR.N8.Data33

noncomputable section

open Polynomial General General.RadiusBound Five


namespace Width

variable {f : ℝ → ℝ} (H : Width f)

include H

theorem cubic : ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    ∀ t, f t = a + b*t + c*t^2 + d*t^3 := by
  obtain ⟨P,hp,hn,he⟩ := H.poly
  refine ⟨_,_,_,_,hn 0,hn 1,hn 2,hn 3,fun t => ?_⟩
  rw [← he,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  norm_num [Finset.sum_range_succ]

theorem mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f x ≤ f y := by
  obtain ⟨a,b,c,d,_,hb,hc,hd,e⟩ := H.cubic
  rw [e,e]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) hc))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) hd)

theorem translated (x : ℝ) (hx : 0 ≤ x) :
    ∃ b c d : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    ∀ t, f (x+t) = f x + b*t + c*t^2 + d*t^3 := by
  obtain ⟨a,b,c,d,_,hb,hc,hd,e⟩ := H.cubic
  refine ⟨b+2*c*x+3*d*x^2,c+3*d*x,d,by positivity,by positivity,hd,?_⟩
  intro t
  rw [e,e]
  ring

end Width

namespace Valid

variable {B : Frame} (H : Valid B)

include H

/-- The odd gain can only decrease. The second coefficient also pays
for any loss of gain at both upper roots. -/
theorem oddCoeffs :
    B.G ≤ B.g ∧ B.g*(B.η+B.k+B.n) ≤ B.G*(B.ξ+B.A+B.N) := by
  obtain ⟨a,b,c,d,_,_,hc,hd,e⟩ := H.odd.cubic
  have h₀ := e 0
  have h₁ := e 1
  have h₂ := e 2
  have h₃ := e 3
  unfold Frame.D Frame.plus Frame.minus at h₀ h₁ h₂ h₃
  constructor
  · linarith only [h₀,h₁,h₂,h₃,hd]
  · linarith only [h₀,h₁,h₂,h₃,hc]

/-- The first two coefficients read from the top of the cubic even width. -/
theorem evenCoeffs :
    B.ρ+B.π+B.γ+B.δ ≤ B.i+B.Y+B.O ∧
    B.i*(B.Y+B.O)+B.Y*B.O ≤ B.ρ*B.π+(B.ρ+B.π)*(B.γ+B.δ)+B.γ*B.δ := by
  obtain ⟨a,b,c,d,_,_,hc,hd,e⟩ := H.even.cubic
  have h₀ := e 0
  have h₁ := e 1
  have h₂ := e 2
  have h₃ := e 3
  unfold Frame.E Frame.F Frame.L at h₀ h₁ h₂ h₃
  constructor
  · linarith only [h₀,h₁,h₂,h₃,hd]
  · linarith only [h₀,h₁,h₂,h₃,hc]

end Valid

end
end SPR.N8.Data33
