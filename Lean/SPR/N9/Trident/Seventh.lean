import SPR.N9.Trident.Upper

/-!
# The two leading terms and the genuine quartic even cost
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Upper

variable {B : Data} (A : Upper B)

open Triple.Leading

theorem coefficients : A.ρ = 1 + e B ∧
    A.ν = -2 * B.L.m - B.γ * B.D.coeff 4 + B.δ * B.E.coeff 3+
      2 * (A.total - B.τ - B.x - B.y) + e B * (2 * A.total - sigma B) := by
  have h₁ := (((square A.b).mul (square B.m)).mul (square B.p)).mul (pair A.L)
  have h₂ := ((square B.x).mul (square B.y)).mul ((square B.τ).mul (pair B.L))
  have h₃ := Triple.Leading.lift (((((Form.linear B.c).mul (Form.linear B.d)).mul
    (Form.linear B.j)).mul (Form.poly B.dw.degree)).times (-B.γ))
  have h₄ := (((line B.r).mul (line B.s)).mul (line B.h)).mul (line B.l)
  have h₅ : Triple.Leading 3 (B.E.coeff 4) (B.E.coeff 3) (fun t => B.E.eval t) :=
    ⟨B.E,⟨A.ed,rfl,rfl⟩,fun _ => rfl⟩
  obtain ⟨ht,hs⟩ := Triple.Leading.eq ((h₂.add h₃).add ((h₄.mul h₅).scale B.δ))
    (h₁.scale A.ρ) (fun t => by
      rw [← A.factor,corner,Data.q,core,Layout.S,Layout.V,Layout.R,Layout.X]
      ring)
  have he : A.ρ = 1 + e B := by unfold e; linarith only [ht]
  refine ⟨he,?_⟩
  unfold ν total sigma e
  unfold e at he
  rw [he] at hs ⊢
  linarith only [hs]

theorem pos : 0 < A.ρ := A.coefficients.1.symm ▸ add_pos_of_pos_of_nonneg zero_lt_one (en B)

end Upper

end
end SPR.N9.Trident

