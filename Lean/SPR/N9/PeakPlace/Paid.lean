import SPR.N9.PeakPlace.Left

/-!
# Two left probes with the same denominator and prefix factors
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

theorem paid (H : P.Sheets) :
    (∑ i, P.R i*q P.model.Z 1^i.val) * P.model.sheets P.model.Z ≤ P.model.cap P.model.Z := by
  have hz := P.model.pZ
  have hp := P.hp.trans (P.left_bounds hz).1
  apply le_of_mul_le_mul_left _ P.sp
  refine le_trans (le_of_eq ?_) ((H.even _ hp).trans (P.S_left hz))
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [R,Box.even,Box.even,P.X_left hz,left,mul_pow]
  have := P.sp
  field_simp

def weight (A : P.Roots) :=
  A.f*((P.j-A.α)*(P.j-A.i)*(P.j-A.k)*(A.n-P.j))
def target (A : P.Roots) := P.X P.t*P.weight A/P.S P.t

theorem at_j (A : P.Roots) :
    P.target A * P.model.sheets P.model.G ≤ P.model.cap P.model.G := by
  have hx := P.X_left (z := P.model.G) P.model.GP
  have hy := P.S_left (z := P.model.G) P.model.GP
  rw [P.j_eq] at hx hy
  rw [A.eval,hx] at hy
  rw [target,div_mul_eq_mul_div,div_le_iff₀ P.sp,weight]
  linarith only [hy]

end Place
end
end SPR.N9.PeakPlace
