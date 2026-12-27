import SPR.N9.PairWidth.Pay

/-!
# Return to the determinant without division at a contact
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

namespace Package
variable (T : Package)

def evenPart := T.P.shift T.ρ * T.P.shift T.π * T.P.shift T.P.γ * T.P.shift T.P.δ
def oddPart := T.P.X^T.s * T.P.shift T.ξ * T.P.shift T.K * T.P.shift T.P.N *
  T.P.tilt T.A T.k
def det := T.evenPart * jet T.P.toSpan T.D + T.oddPart * jet T.P.toSpan T.E

theorem first :
    T.Q*(T.B*T.P.fcn) = T.evenPart * jet T.P.toSpan T.D := by
  calc
    _ = (T.B*T.baseB) * (T.P.shift T.π * T.P.shift T.P.Y * T.P.fcn) := by
      unfold Q
      ring
    _ = T.evenPart * jet T.P.toSpan T.D *
        (T.P.shift T.P.Y*(T.P.shift T.P.Y)⁻¹)*(T.P.shift T.P.i*(T.P.shift T.P.i)⁻¹) := by
      rw [T.payB]
      unfold Stage.fcn evenPart
      ring
    _ = _ := by rw [T.P.inverse T.P.Yp,T.P.inverse T.P.ip,mul_one,mul_one]

theorem second (L : Rates) (h : T.E = expand T.P L) :
    T.Q*(T.J*(T.P.tilt T.A T.k*T.P.kernel L)) = T.oddPart * jet T.P.toSpan T.E := by
  calc
    _ = (T.J*T.baseJ)*(T.P.tilt T.A T.k*T.P.kernel L) *
        (T.P.shift T.P.Y*T.P.shift T.K*T.P.shift T.P.α*T.P.X^T.s) := by
      unfold Q baseB baseJ
      rw [pow_succ T.P.X]
      ring
    _ = (T.P.kernel L*(T.P.shift T.P.Y*T.P.shift T.P.i^2*T.P.shift T.P.α)) *
        (T.P.X^T.s*T.P.shift T.ξ*T.P.shift T.K*T.P.tilt T.A T.k) := by
      rw [T.payJ]
      ring
    _ = _ := by rw [product,h]; unfold oddPart; ring

/-- Both readings and both derivatives are reconstructed with the same numerator. -/
theorem obtain_test : ∃ U : Jet, T.Q*U = T.det ∧ ∀ b, T.P.dd b U ≤ 0 := by
  obtain ⟨L,h⟩ := expansion T.P T.even T.evenDeg T.α0
  refine ⟨T.P.test L T.A T.k T.B T.J,?_,T.evaluation L h⟩
  rw [Stage.test,mul_add,T.first,T.second L h]
  rfl

end Package

end
end SPR.N9.PairWidth
