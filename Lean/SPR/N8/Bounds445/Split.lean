import SPR.N8.Bounds445.Open

/-!
# All physical endpoints belong to the union of the two closed children
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

include h

/-- Both children retain all the auxiliary bounds of the parent. -/
theorem split (j : ℕ) : Fits P (b.left j) ∨ Fits P (b.right j) := by
  match j with
  | 0 =>
    rcases le_total P.G.i (val (mid b.i b.I)) with hl | hr
    · left
      exact { h with I := ⟨h.i.nn,hl⟩ }
    · right
      exact { h with i := hr }
  | 1 =>
    rcases le_total P.G.b (val (mid b.b b.B)) with hl | hr
    · left
      exact { h with B := ⟨h.b.nn,hl⟩ }
    · right
      exact { h with b := hr }
  | 2 =>
    rcases le_total P.G.δ (val (mid b.d b.D)) with hl | hr
    · left
      exact { h with D := ⟨h.d.nn,hl⟩ }
    · right
      exact { h with d := hr }
  | 3 =>
    rcases le_total P.G.J (val (mid b.j b.J)) with hl | hr
    · left
      exact { h with J := ⟨h.j.nn,hl⟩ }
    · right
      exact { h with j := hr }
  | 4 =>
    rcases le_total P.G.H (val (mid b.h b.H)) with hl | hr
    · left
      exact { h with H := ⟨h.h.nn,hl⟩ }
    · right
      exact { h with h := hr }
  | 5 =>
    rcases le_total P.xp (val (mid b.x b.X)) with hl | hr
    · left
      exact { h with X := ⟨h.x.nn,hl⟩ }
    · right
      exact { h with x := hr }
  | _+6 =>
    rcases le_total P.G.z (val (mid b.z b.Z)) with hl | hr
    · left
      exact { h with Z := ⟨h.z.nn,hl⟩ }
    · right
      exact { h with z := hr }

end Fits

end
end SPR.N8.Bounds445
