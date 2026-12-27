import SPR.N8.Bounds445.Margin

/-!
# The upper bound for χ from the positive early margin
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Early445

theorem q₀ (P : Profile) :
    P.χ * (P.G.b*(1+(P.G.a-P.G.b)*(Early445.shift P.G/P.G.u))) ≤
    (1-P.G.b+P.r)*(1-P.G.b*(Early445.shift P.G/P.G.u)) := by
  have he := amount P.early
  rw [mul_right_comm P.G.m,← s₀] at he
  rw [← gr₀]
  have hs := add_pos (sub_pos.mpr P.G.b1) P.rpos
  rw [mul_comm (ratio _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [← g₀ P.G] at he
  linarith only [he]

include h

theorem qTop : Hi b.qTop P.χ := by
  let d := h.b.mul (Lo.one.add (h.gap.mul h.spread))
  have h₁ : P.G.b*(Early445.shift P.G/P.G.u) ≤ 1 := by
    rw [s₀]
    exact mul_le_one₀ (m1 _) (sp _).le (s1 _)
  exact upper (((h.b.comp P.G.b1.le).add h.R).mul ((h.b.mul h.spread).comp h₁)) d h.Q (q₀ P)

end Fits

end
end SPR.N8.Bounds445
