import SPR.N9.RightPair.Monic

/-!
# An exact affine decomposition at both marks
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial SecPair PairWidth

namespace Odd
variable (P : Span) (D : ℝ[X]) (K i : ℝ)

def part := jet P D * (P.X⁻¹)^2 * (P.shift K)⁻¹
def paid := part P D K * (P.shift i)⁻¹

theorem decomposition (hp : 0 < P.p) (hk : K < P.p) :
    part P D K - P.X =
      (jet P (residue D K) * (P.X⁻¹)^3) * (P.X * (P.shift K)⁻¹) := by
  have hx : P.X * P.X⁻¹ = 1 := by simpa [Span.shift] using P.inverse hp
  have hu : jet P (residue D K) = jet P D - P.X^3*P.shift K := by
    simp [residue,Span.shift]
  rw [hu,part]
  calc
    _ = jet P D * (P.X⁻¹)^2 * (P.shift K)⁻¹ * (P.X*P.X⁻¹) -
        P.X*(P.X*P.X⁻¹)^3*(P.shift K*(P.shift K)⁻¹) := by
      rw [hx,P.inverse hk]
      ring
    _ = _ := by ring

theorem remainder (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (ht : D.coeff 4 = 1) (hk : 0 < K) (hp : K < P.p) :
    Down (part P D K - P.X) := by
  rw [decomposition P D K (hk.trans hp) hp]
  have hr : Down (P.X * (P.shift K)⁻¹) := by
    simpa [Span.shift] using P.ratio hk.le hp
  exact (scaledDown (hk.trans hp) (residue_positive hc ht hk)
    (residue_degree hd ht) (fun _ h => residue_eval hc ht hk h)).mul hr

end Odd

end
end SPR.N9.RightPair
