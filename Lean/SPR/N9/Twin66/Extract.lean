import SPR.N9.Twin66.Odd

/-!
# Two exact finite differences recover the physical second and third powers
-/
namespace SPR.N9.Twin66
noncomputable section

namespace Gaps
variable {G : Gaps} (D : Coeffs G)

def cubic (G : Gaps) := 1-G.a-G.q*G.R + G.i*(G.X+G.Y-G.e)+G.B*G.d

def square (G : Gaps) :=
  G.R-G.X-G.Y+G.e + G.i*(G.e*(G.X+G.Y+G.d)-G.X*G.Y)

/-- Symmetric differences kill the other parity, including the quartic
coefficient in the first identity. -/
theorem coeff3 : cubic G = D.c₃ + 4*G.V*G.B := by
  have h (t) := D.expansion t
  unfold Gaps.width at h
  unfold cubic Gaps.R Gaps.e
  linear_combination (h 2 - h (-2) - 2*h 1 + 2*h (-1))/12 - G.d*G.aq

theorem coeff2 : square G =
    D.c₂ + (3*G.V-G.d)*D.c₃ + (6*G.V^2-4*G.V*G.d+G.d^2)*G.B := by
  have h (t) := D.expansion t
  have h₃ := coeff3 D
  unfold Gaps.width at h
  unfold cubic Gaps.R Gaps.e at h₃
  unfold square Gaps.R Gaps.e
  linear_combination (16*h 1 + 16*h (-1) - h 2 - h (-2) - 30*h 0)/24 - G.d*h₃

end Gaps

end
end SPR.N9.Twin66
