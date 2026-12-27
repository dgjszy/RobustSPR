import SPR.N9.PairWidth.Package

/-!
# Clearing only positive factors at the two nodes
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

namespace Package
variable (T : Package)

def baseB := T.P.shift T.K^3 * T.P.shift T.P.α * T.P.X^(T.s+1)
def baseJ := T.P.shift T.K^2 * T.P.shift T.π * T.P.X
def Q := T.P.shift T.P.Y * T.P.shift T.π * T.baseB

theorem base_pos (b : Bool) : 0 < val T.baseB b := by
  simp only [baseB,val_mul,SecPair.val_pow]
  exact mul_pos (mul_pos (pow_pos (T.P.away T.Kp b) _) (T.P.away T.P.αp b))
    (pow_pos (T.hp.trans_le (T.P.lower b)) _)

theorem Jpos (b : Bool) : 0 < val T.baseJ b := by
  simp only [baseJ,val_mul,SecPair.val_pow]
  exact mul_pos (mul_pos (pow_pos (T.P.away T.Kp b) _) (T.P.away T.πp b))
    (T.hp.trans_le (T.P.lower b))

theorem Qpos (b : Bool) : 0 < val T.Q b :=
  mul_pos (mul_pos (T.P.away T.P.Yp b) (T.P.away T.πp b)) (T.base_pos b)

theorem payB : T.B*T.baseB =
    T.P.shift T.P.i * T.P.shift T.ρ * jet T.P.toSpan T.D := by
  calc
    _ = (T.P.shift T.K * (T.P.shift T.K)⁻¹)^3 *
        (T.P.shift T.P.α * (T.P.shift T.P.α)⁻¹) *
        (T.P.X*T.P.X⁻¹)^(T.s+3) * (T.P.shift T.P.i * T.P.shift T.ρ * jet T.P.toSpan T.D) := by
      unfold B baseB
      rw [mul_pow T.P.X]
      ring
    _ = _ := by simp only [T.P.inverse T.Kp,T.P.inverse T.P.αp,T.Xi,one_pow,one_mul]

theorem payJ : T.J*T.baseJ = T.P.shift T.P.i^2 * T.P.shift T.ξ := by
  calc
    _ = (T.P.shift T.K * (T.P.shift T.K)⁻¹)^2 *
        (T.P.shift T.π * (T.P.shift T.π)⁻¹) *
        (T.P.X*T.P.X⁻¹) * (T.P.shift T.P.i^2 * T.P.shift T.ξ) := by unfold J baseJ; ring
    _ = _ := by simp only [T.P.inverse T.Kp,T.P.inverse T.πp,T.Xi,one_pow,one_mul]

end Package

end
end SPR.N9.PairWidth
