import SPR.N8.Triple.Upper
import SPR.N8.Triple.Leading
import SPR.N8.Five.Parts

/-!
# Reading the seventh coefficient of the upper corner
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five

namespace Upper

variable {B : Data} (A : Upper B)

open Leading

theorem coefficients : A.ρ = 1 + e B ∧
    A.ν = -2 * B.L.m - B.γ * B.D.coeff 3 + B.δ * B.E.coeff 3+
      2 * (A.total - B.τ - B.x - B.y) + e B * (2 * A.total - sigma B) := by
  have h₁ := (((square A.b).mul (square B.m)).mul (square B.p)).mul (pair A.L)
  have h₂ := ((square B.x).mul (square B.y)).mul ((square B.τ).mul (pair B.L))
  have h₃ := Leading.lift ((B.Tform.mul (Form.poly B.dd)).times B.γ)
  have h₄ := (((line B.r).mul (line B.s)).mul (line B.h)).mul (line B.l)
  have h₅ : Leading 3 (B.E.coeff 4) (B.E.coeff 3) (fun t => B.E.eval t) :=
    ⟨B.E,⟨A.ed,rfl,rfl⟩,fun _ => rfl⟩
  obtain ⟨ht,hs⟩ := Leading.eq ((h₂.add h₃).add ((h₄.mul h₅).scale B.δ))
    (h₁.scale A.ρ) (fun t => by
      rw [← A.factor,corner,Data.q,Layout.S,Layout.V,Layout.R,Layout.X]
      ring)
  have he : A.ρ = 1+e B := by unfold e; linarith only [ht]
  refine ⟨he,?_⟩
  unfold ν total sigma e
  unfold e at he
  rw [he] at hs ⊢
  linarith only [hs]

theorem pos : 0 < A.ρ := A.coefficients.1.symm ▸ add_pos_of_pos_of_nonneg zero_lt_one (en B)

end Upper

end
end SPR.N8.Triple
