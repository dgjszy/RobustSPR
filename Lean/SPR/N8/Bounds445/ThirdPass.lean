import SPR.N8.Bounds445.Allowance
import SPR.N8.Bounds445.Budget

/-!
# The early contraction preserves membership
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

private theorem certified {a b c : ℕ} {x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : Hi c x) : Hi (if a == 0 || b == 0 then 0 else c) x := by
  simpa [ha,hb] using ht

include h

private theorem rebuildThird {nw nf ncost nwide nQ : ℕ}
    (hw : Hi nw P.G.w)
    (hf : Hi nf P.f)
    (hcost : Hi ncost P.G.F)
    (hwide : Hi nwide P.G.U)
    (hQ : Hi nQ P.χ) :
    Fits P { b with w := nw, f := nf, cost := ncost, wide := nwide, Q := nQ } :=
  { h with w := hw, f := hf, cost := hcost, wide := hwide, Q := hQ }

theorem third : Fits P b.third := by
  have he : b.alpha ≠ 0 := (h.alpha.pos (Early445.positive P.early)).ne'
  have hf : b.mu ≠ 0 := (h.mu.pos P.early.μp).ne'
  exact rebuildThird h
    (h.wTop)
    (h.fHi)
    (h.total)
    (certified he hf h.wideHi)
    (h.qTop)

end Fits

end
end SPR.N8.Bounds445
