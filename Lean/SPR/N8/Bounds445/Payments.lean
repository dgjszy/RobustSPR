import SPR.N8.Bounds445.FirstCost
import SPR.N8.Bounds445.Paid

/-!
# Price comparisons preserve both the profile and the positive lower endpoint of i
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

include h

private theorem rebuildSecond {l a z i j : ℕ}
    (hl : Lo l P.lam₀) (ha : Lo a P.G.H) (hz : Lo z P.G.z) (hi : Lo i P.G.i)
    (hj : Hi j P.G.J) (hp : 0 < i) :
    Fits P { b with l := l, h := a, z := z, i := i, J := j } ∧
      0 < ({ b with l := l, h := a, z := z, i := i, J := j } : Cell).i :=
  ⟨{ h with l := hl, h := ha, z := hz, i := hi, J := hj }, hp⟩

theorem second (R : Ready b) :
    Fits P b.secondCost ∧ 0 < b.secondCost.i := by
  unfold Cell.secondCost
  split
  · rename_i hp
    exact h.rebuildSecond
      (h.l.best ((h.fromB₁ hp R).best (h.fromB₂ hp R)))
      (h.h.best (h.hLow R hp))
      (h.z.best (h.zLow R hp))
      (h.i.best (h.iLow R hp))
      (h.J.best (h.jUpper R hp))
      (lt_of_lt_of_le R.left (le_max_left _ _))
  · exact ⟨h,R.left⟩

private theorem updated {c : Cell} {a : ℕ} (hc : Fits P c ∧ 0 < c.i)
    (he : Lo a P.G.b) :
    Fits P { c with b := max b.b a } ∧ 0 < ({ c with b := max b.b a } : Cell).i :=
  ⟨{ hc.1 with b := h.b.best he },hc.2⟩

theorem prices (V : Conditions P) (hi : 0 < b.i) (hw : b.w < unit) :
    Fits P b.prices ∧ 0 < b.prices.i := by
  unfold Cell.prices
  split
  · exact ⟨h,hi⟩
  · rename_i he
    have hr : Ready b := ⟨hi,hw,by simpa using he⟩
    rw [if_neg (not_lt.mpr (h.feasible V hr))]
    exact h.updated (h.second hr) (h.floorB V hr)

end Fits

end
end SPR.N8.Bounds445
