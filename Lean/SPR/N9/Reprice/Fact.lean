import SPR.N9.Reprice.Test
import SPR.N9.PairWidth.End

/-!
# Clearing the shifted pole in the original determinant
-/
namespace SPR.N9.Reprice
noncomputable section

open Polynomial SecPair PairJet PairWidth

variable (P : Stage)

def factor (L : Rates) :=
  const L.a*g₀ P + const L.b*g₁ P + const L.c*g₂ P +
    (P.shift P.α)⁻¹*(const L.e + const L.f*P.X)*P.shift P.N

private theorem multiply {i a Y : Jet} (hi : i*i⁻¹ = 1) (ha : a*a⁻¹ = 1)
    (hy : Y*Y⁻¹ = 1) (A B C r N : Jet) :
    (A*(N*Y⁻¹*a⁻¹) + B*(N*Y⁻¹*i⁻¹*a⁻¹) + C*(N*Y⁻¹*i⁻¹*a⁻¹*a⁻¹) +
      a⁻¹*r*N) * (Y*i*a^2) = (C + (B + (A+r*Y)*i)*a)*N := by
  calc
    _ = (C*(Y*Y⁻¹)*(i*i⁻¹)*(a*a⁻¹)^2 + (B*(Y*Y⁻¹)*(i*i⁻¹)*(a*a⁻¹) +
       (A*(Y*Y⁻¹)*(a*a⁻¹)+r*Y*(a*a⁻¹))*i)*a)*N := by ring
    _ = _ := by rw [hi,hy,ha]; ring

theorem restored (L : Rates) :
    factor P L * (P.shift P.Y * P.shift P.i * P.shift P.α^2) =
      jet P.toSpan (PairWidth.expand P L) * P.shift P.N := by
  rw [jet_expand,add_comm (const L.f*P.X)]
  exact multiply (P.inverse P.ip) (P.inverse P.αp) (P.inverse P.Yp)
    (const L.a) (const L.b) (const L.c) (const L.e + const L.f * P.X) (P.shift P.N)

theorem separate (L : Rates) (B J : Jet) :
    test P L B J = B*P.fcn + J*factor P L := by
  unfold test factor
  ring

end
end SPR.N9.Reprice
