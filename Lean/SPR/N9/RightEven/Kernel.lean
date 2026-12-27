import SPR.N9.RightEven.Unit

/-!
# Expansion into five jets with the displaced pole retained
-/
namespace SPR.N9.RightEven
noncomputable section

open Polynomial SecPair PairJet PairWidth

namespace Frame
variable (P : Frame)

def node (G : Jet) :=
  P.shift P.N * (((P.shift P.Y)⁻¹ * G) * (-P.shift P.W))

def rest (R : Jet) := P.shift P.N * (R * (-P.shift P.W))

def packet (R : Jet) (L : Rates) :=
  const L.a * P.node (P.core * R) +
  const L.b * P.node (P.core * (P.shift P.i)⁻¹ * R) +
  const L.c * P.node (P.core * (P.shift P.i)⁻¹ * R * (P.shift P.α)⁻¹) +
  const L.e * P.rest (P.core * R) +
  const L.f * P.rest ((P.shift P.m)⁻¹ * R)

/-- The packet is defined with the factor [i]/[m] already canceled. -/
theorem clear (R : Jet) (L : Rates) :
    P.packet R L * (P.shift P.Y * P.X * P.shift P.m * P.shift P.i * P.shift P.α) =
    jet P.toSpan (P.expand L) * P.rest R := by
  have x : P.X * P.X⁻¹ = 1 := by simpa [Span.shift] using P.inverse P.pp
  rw [packet,jet_expand]
  unfold node core rest
  let y := P.shift P.Y
  let A := P.shift P.α
  let i := P.shift P.i
  let M := P.shift P.m
  let D := (P.X * P.X⁻¹) * (M * M⁻¹)
  have hd : D = 1 := by unfold D M; rw [x,P.inverse P.mp,one_mul]
  calc
    _ = (const L.c * D * (i * i⁻¹) * (A * A⁻¹) * (y * y⁻¹) +
        (const L.b * D * (i * i⁻¹) * (y * y⁻¹) +
          (const L.a * D * (y * y⁻¹) +
            (const L.f * P.X * (M * M⁻¹) + const L.e * D) * y) * i) * A) *
          (P.shift P.N * (R * (-P.shift P.W))) := by
        unfold D y A i M
        ring
    _ = _ := by
      rw [hd]
      unfold y A i M
      rw [P.inverse P.ip,P.inverse P.mp,P.inverse P.αp,P.inverse P.Yp]
      ring

end Frame

end
end SPR.N9.RightEven
