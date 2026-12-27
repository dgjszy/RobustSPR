import SPR.N9.LowJet.Interpolate

/-!
# A five-variable comparison of the two slopes with the common gain
-/
namespace SPR.N9.Jump
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- A genuine polynomial even at coincident arguments. -/
def fall (Z M s u B T : R) :=
  (Z + M * B - (N 1 - T) * M) * (N 1 + s * B) ^ 2 * (N 1 + u * B) -
    (N 1 - T) * (Z + M * T) *
      (s * (N 2 + s * (B + T)) * (N 1 + u * B) + u * (N 1 + s * T) ^ 2)

def j (d B T r w : R) :=
  let H := (N 1 + d) * (N 1 + B * d)
  let Z := H - (N 1 - d + B * d) * w
  let U := w * (N 1 + d) * (N 2 * (N 1 + B * d) + B * d * w)
  fall Z (d * (Z + U)) ((N 1 - r) * d) ((N 1 - r ^ 2) * d) B T

def q (d B T r w : R) :=
  let H := (N 1 + d) * (N 1 + B * d)
  let Z := H - (N 1 - d + B * d) * w
  (N 8 + N 19 * w) * Z * (N 1 + T * d) -
    r ^ 2 * T * (N 1 + d) ^ 2 * (N 2 * (N 1 + B * d) + B * d * w) * (N 12 + N 6 * w)

/-- Thirty times the angular test. -/
def phi (d B T r w : R) :=
  let h := N 1 + d
  let b := N 1 + B * d
  let t := N 1 + T * d
  let e := N 1 - d + B * d
  N 30 * (r ^ 2 - (N 1 - r) ^ 2 * t * b) * (t + T * d * w) *
    ((b + B * d * w) ^ 2 * h - e * w * b) -
    (N 1 + (N 1 - r) * T * d) ^ 2 * (N 40 - N 9 * w) * w * b * (h * b + (e + B * d * h) * w)

def edge (a b : ℕ) (w : R) := (N 2 - N 3 * w) * N a + N 3 * w * N b

def coeff (s : Weights) (T r w : R) :=
  mix T (mix r (edge s.a s.b w) (edge s.c s.d w))
    (mix r (edge s.e s.f w) (edge s.g s.h w))

def pair (d B T r w : R) (a b c : Weights) :=
  (N 1 - d) * (N 1 - B) * coeff a T r w +
    d * (N 1 - B) * coeff b T r w + d * B * coeff c T r w

def m₁ (d B T r w : R) :=
  N 2 + pair d B T r w ⟨0,0,0,10,0,1,0,14⟩ ⟨0,0,4,8,0,0,4,9⟩ ⟨0,0,0,0,0,0,3,0⟩

def m₂ (d B T r w : R) :=
  pair d B T r w ⟨0,0,0,0,0,0,0,0⟩ ⟨1,1,1,1,1,2,1,1⟩ ⟨1,1,0,0,2,0,0,0⟩

def m₃' (d B T r w : R) :=
  pair d B T r w ⟨0,0,0,2,0,0,0,4⟩ ⟨0,1,2,0,0,0,14,8⟩ ⟨0,0,0,0,1,0,0,0⟩

def total (d B T r w : R) :=
  N 30 * m₁ d B T r w * j d B T r w + N 30 * m₂ d B T r w * q d B T r w +
    m₃' d B T r w * phi d B T r w
end

def box := subAt 4 (N 2 * .var 4) (N 3)
  (total (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

set_option maxRecDepth 90000
theorem cube_ok : Radix.check 5 (turn 4 (turn 3 (turn 2 (turn 1 (turn 0 box))))) = true := by
  decide +kernel
end
end SPR.N9.Jump
