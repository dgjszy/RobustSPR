import SPR.N9.Twin66.Fee
import SPR.N9.Twin66.Necessary

/-!
# All scalar readings arise from the same pair of projections
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Five (Form)
variable {L : Frame} {I : Plot L} {P : Bridge I}

namespace Gaps

/-- A physical projection retaining both pole distances, the actual
quartic charge, and the full width polynomial. -/
structure Source (G : Gaps) extends Coeffs G, Budget G where
  c : ℝ
  κ : ℝ
  sc : G.σ/G.V < c
  price₁ : G.g+c+2*G.w-G.i+G.q < κ
  kl : κ < G.ℓ
  fee : G.unitFee < 2*(1-G.σ)*G.w + G.a*κ*(1+G.V*c)
  short : 5 ≤ 7*G.H → G.cost < G.M^2*G.leading+G.constant

end Gaps

theorem Marked.source (T : Marked L) (I : Plot L) :
    Nonempty (Gaps.Source (T.distances I)) := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨R⟩ := P.roots
  exact ⟨⟨T.coeffs I,T.budget I,Marked.c₃ R,Marked.κ R,T.pole_low R,T.toll R,
    T.klt R,T.fee R,T.short I⟩⟩

/-- The same conclusion applies to both orientations of 03344668. -/
theorem necessary {D : Data} (S : Strip D) (m : Pin D 6 false) :
    ∃ G : Gaps, Nonempty G.Source := by
  obtain ⟨L,⟨T⟩⟩ := normalize S m
  obtain ⟨I⟩ := L.plot
  exact ⟨_,T.source I⟩

end
end SPR.N9.Twin66
