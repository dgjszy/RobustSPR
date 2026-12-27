import SPR.N9.EndPair.Axes
import SPR.N9.EndPair.Borrow
import SPR.N9.Coupled.Pair

/-!
# The last contact controls the leading coefficient of the lower sheet
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem corner (u v : Bool) :
    C.sheet u v = C.Xw * C.F u + C.Vw * C.H v := rfl

theorem original :
    C.base = C.F false*C.H false*C.sheet true true + C.F true*C.H true*C.sheet false false := by
  rw [base,C.corner,C.corner]
  ring

def weight := (C.F true).coeff 4 * (C.H true).coeff 4
def newJ := Coupled.jointFactor (C.move.k*C.weight) C.start C.π C.γ C.δ C.ξ C.K C.N C.farPole
def Lp := C.F false*C.H false*C.sheet true true + C.newJ*C.sheet false false
theorem cross :
    C.Lp = C.F false*C.H false*C.sheet true true + C.newJ*C.sheet false false := rfl

theorem X4 : C.Xw.natDegree ≤ 4 := C.deg _
theorem V5 : C.Vw.natDegree ≤ 5 :=
  natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le (C.deg true))

theorem lower8 : (C.sheet false false).natDegree ≤ 8 := by
  rw [C.corner]
  exact (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add C.X4 (C.edge false false)))
    (natDegree_mul_le.trans (Nat.add_le_add C.V5 C.cubic)))

theorem upper9 : (C.sheet true true).natDegree ≤ 9 := by
  rw [C.corner]
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le.trans (Nat.add_le_add C.X4 (C.edge false true))).trans (by decide)
  exact natDegree_mul_le.trans (Nat.add_le_add C.V5 (C.edge true true))

theorem small7 : (C.F false*C.H false).natDegree ≤ 7 :=
  natDegree_mul_le.trans (Nat.add_le_add (C.edge false false) C.cubic)

theorem large8 : C.newJ.natDegree ≤ 8 :=
  Coupled.degree_bound _ _ _ _ _ _ _ _ _

theorem bound : C.Lp.natDegree ≤ 16 := by
  rw [C.cross]
  exact (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add C.small7 C.upper9))
    (natDegree_mul_le.trans (Nat.add_le_add C.large8 C.lower8)))

end Chart

end
end SPR.N9.EndPair
