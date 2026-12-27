import SPR.N9.PairWidth.Formula

/-!
# The exact quartic remainder in the jet algebra
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

variable (P : Stage)

private theorem multiply {i a Y : Jet} (hi : i*i⁻¹ = 1) (ha : a*a⁻¹ = 1)
    (hy : Y*Y⁻¹ = 1) (A B C r N : Jet) :
    (A*(N*Y⁻¹*i⁻¹) + B*(N*Y⁻¹*i⁻¹*i⁻¹) + C*(N*Y⁻¹*i⁻¹*i⁻¹*a⁻¹) +
      i⁻¹*r*N) * (Y*i^2*a) = (C + (B + (A+r*Y)*i)*a)*N := by
  calc
    _ = (C*(Y*Y⁻¹)*(i*i⁻¹)^2*(a*a⁻¹) + (B*(Y*Y⁻¹)*(i*i⁻¹)^2 +
       (A*(Y*Y⁻¹)*(i*i⁻¹)+r*Y*(i*i⁻¹))*i)*a)*N := by ring
    _ = _ := by rw [hi,hy,ha]; ring

theorem product (L : Rates) :
    P.kernel L * (P.shift P.Y * P.shift P.i^2 * P.shift P.α) =
      jet P.toSpan (expand P L) * P.shift P.N := by
  rw [jet_expand,add_comm (const L.f*P.X)]
  exact multiply (P.inverse P.ip) (P.inverse P.αp) (P.inverse P.Yp)
    (const L.a) (const L.b) (const L.c) (const L.e + const L.f * P.X) (P.shift P.N)

end
end SPR.N9.PairWidth
