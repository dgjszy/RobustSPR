import SPR.N9.Anchor.Factors

/-!
# Exact elimination of physical readings without changing the first scale
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

theorem at_a :
    (-L.n L.r * L.n L.s * L.n L.h * L.n L.l) *
      (L.n L.ρ * L.n L.π * L.n L.γ * L.n L.δ) * L.gain =
    L.a / L.τ * (L.n L.c * L.n L.d * L.n L.j * L.n L.z) *
      (L.n L.η * L.n L.B * L.n L.L₀ * L.n L.o) := by
  rw [neg_mul,neg_mul,neg_mul,← L.P_a,← L.F_a,← L.C₀_a,← L.H₀_a,← neg_div,
    div_mul_div_comm,div_mul_div_comm,div_mul_div_comm]
  rw [← L.a_row,← L.τ_row]
  unfold gain
  have hf := L.Fτ.ne'
  rw [div_mul_div_comm]
  rw [mul_right_comm (L.P.eval L.τ)]
  exact mul_div_mul_right _ _ hf

theorem at_b :
    L.κ * (L.F.eval L.b / L.E.eval L.b) =
    (1 + L.odds) * (L.w L.c * L.m L.d * L.m L.j * L.m L.z) *
      (L.w L.ξ * L.m L.A * L.m L.N * L.m L.W) := by
  rw [show L.w L.c = -L.m L.c by rw [L.wm_eq]; ring,
      show L.w L.ξ = -L.m L.ξ by rw [L.wm_eq]; ring]
  simp only [neg_mul,mul_neg,neg_neg,← L.C₀_b,← L.H_b]
  rw [L.odds_eq,κ,L.Qb,L.Qτ]
  have ht := L.τp
  have h₁ := L.Eb
  have h₂ := L.Gτ
  have h₃ := L.Cτ
  have h₄ := L.Hτ
  have hb : 0 < L.b := L.mid.pos
  field_simp
  linear_combination L.b_row

theorem price_identity :
    L.odds * (1 + L.gain) * (L.m L.s * L.m L.h * L.m L.l) = L.x * L.α * L.κ := by
  have he : L.m L.s * L.m L.h * L.m L.l = -L.x * (L.P.eval L.b / L.P.eval L.τ) := by
    have hr : -L.x * L.m L.r = 1 := by
      have := sub_pos.mpr L.τr
      have := sub_pos.mpr L.rb
      unfold x m
      field_simp
      ring
    rw [L.P_b,← mul_assoc,← mul_assoc,← mul_assoc _ (L.m L.r),hr,one_mul]
  rw [he,L.gain_eq,odds,α,κ,L.Qτ,L.Qb]
  have h₁ := L.Eb
  have h₂ := L.Gτ
  have h₃ := L.Cτ
  have h₄ := L.Pτ
  have h₅ := L.F₀τ.ne
  have ht := L.τp
  have hb : 0 < L.b := L.mid.pos
  field_simp
  linear_combination -(L.E.eval L.τ * L.x * L.P.eval L.b) * L.τ_row

end Frame

end
end SPR.N9.Anchor

