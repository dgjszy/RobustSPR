import SPR.N8.Fourth.Window

/-!
# Scaling the two interpolation residues
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Horizontal

variable {S Q : ℝ[X]} (P : Horizontal.Data S Q)

theorem first :
    let L := P.w-P.c
    ((P.c - P.a) / L) * ((P.c - P.b) / L) ^ 2/
      (((P.c - P.α) / L) * ((P.u - P.c) / L) * ((P.v - P.c) / L)) = P.toLayout.first / L := by
  have h₀ := sub_pos.mpr P.cw
  have h₁ := sub_pos.mpr P.αc
  have h₂ := sub_pos.mpr P.cu
  have h₃ := sub_pos.mpr P.cv
  dsimp only [Layout.first]
  field_simp

theorem last {s : ℝ} (hs : s ^ 2 = (P.w - P.d) / (P.w - P.c)) :
    let L := P.w-P.c
    let D := (P.d-P.c)/L
    (D + (P.c - P.b) / L) ^ 2 * s ^ 2 / ((D - (P.u - P.c) / L) * (D - (P.v - P.c) / L))*
      ((D + (P.c - P.a) / L) / (D + (P.c - P.α) / L)) = P.toLayout.last / L := by
  have h₀ := sub_pos.mpr P.cw
  have h₁ := sub_pos.mpr (P.αc.trans P.cd)
  have h₂ := sub_pos.mpr P.ud
  have h₃ := sub_pos.mpr P.vd
  have he (x : ℝ) : (P.d-P.c)+(P.c-x) = P.d-x := by ring
  have hf (x : ℝ) : (P.d-P.c)-(x-P.c) = P.d-x := by ring
  simp only [hs,← add_div,← sub_div,he,hf,Layout.last]
  field_simp

end
end SPR.N8.Fourth
