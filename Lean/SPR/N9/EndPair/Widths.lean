import SPR.N9.EndPair.Span
import SPR.N9.RightPair.Width

/-!
# Both reversed ordinary widths normalized by the actual upper edges
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open PairWidth RightEven PairJet

def focus (e : Bool) := (C.A.A e true).coeff 4
def normal (e : Bool) := Polynomial.C (C.focus e)⁻¹ * C.A.W e
abbrev E := C.normal false
abbrev Dₒ := C.normal true

theorem κp : 0 < C.κ := C.Fp true
theorem focus_pos (e : Bool) : 0 < C.focus e := by
  cases e
  · exact C.κp
  exact C.θp

theorem regular (e : Bool) :
    C.A.W e = Polynomial.C (C.focus e) * C.normal e := by
  rw [normal,← mul_assoc,← map_mul,mul_inv_cancel₀ (C.focus_pos e).ne',map_one,one_mul]

theorem coeffs (e : Bool) : PositiveCoeffs (C.normal e) := by
  intro j
  rw [normal,coeff_C_mul]
  exact mul_nonneg (inv_pos.mpr (C.focus_pos e)).le (C.widths e j)

theorem size (e : Bool) : (C.normal e).natDegree ≤ 4 :=
  (natDegree_C_mul_le ..).trans
    ((natDegree_sub_le ..).trans (max_le (C.edge e true) (C.edge e false)))

theorem odd_top : C.Dₒ.coeff 4 = 1 := by
  have h0 : (C.A.A true false).coeff 4 = 0 :=
    coeff_eq_zero_of_natDegree_lt (C.cubic.trans_lt (by decide))
  rw [Dₒ,normal,coeff_C_mul,Data.W,coeff_sub,h0,sub_zero]
  exact inv_mul_cancel₀ (C.focus_pos true).ne'

theorem even_zero : C.E.eval 0 = 0 := by rw [E,normal,eval_mul,C.zero,mul_zero]

theorem newton : ∃ L : Rates, C.E = C.P.expand L ∧ L.c ≤ C.α * L.b :=
  C.P.expansion (C.coeffs false) (C.size false) C.even_zero

end Chart

end
end SPR.N9.EndPair
