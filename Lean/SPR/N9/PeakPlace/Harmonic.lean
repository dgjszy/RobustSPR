import SPR.N9.PeakPlace.Odd
import SPR.N9.PeakPlace.Stationary
import SPR.N9.PeakPlace.Fee

/-!
# The harmonic inequality for the 04466 pattern at degree nine
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

/-- The harmonic lower bound uses actual 044, two distinct 6s, and the true
first and fourth band edges. The residual quadratic can have extra zeros. -/
theorem harmonic (B : Box) (H : B.Sheets) (A : B.Roots) :
    2*B.L.m*B.h*B.j < B.L.p*(B.h+B.j) := by
  by_contra! h
  obtain ⟨t,hj,hl,hk,hm⟩ := B.maximum H
  let P : Place := ⟨B,t,hj,hl,hk,hm,h⟩
  obtain ⟨h1,h2⟩ := P.stationary
  exact P.model.impossible P.Rp P.Op P.total h1 h2 (P.paid H)
    (fun x hx _ => P.all_right H x hx) (P.at_j A)
    (div_nonneg (P.ep 0) (P.weight_pos A).le) (P.constant A) (P.price A)

end
end SPR.N9.PeakPlace
