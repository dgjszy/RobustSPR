import SPR.N8.TailPeak.Polys

/-!
# Remaining tests after elimination of the distance to the last even root
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def baseG (k : Mode) : R := if k = narrow then N 720 else N 600
def baseE (k : Mode) (x : R) : R := if k = narrow then N 16*x-N 2850 else N 0
def top (k : Mode) (x : R) := if k = slow then N 5*x else x
def bot (k : Mode) (x : R) := if k = slow then N 840-N 2*x else N 240-x

def cost (k : Mode) (x y o : R) :=
  let a := N 2*x
  let D := bot k x
  let d := scale*D
  let G := scale*top k x*(N 1-y)+baseG k*D*y
  let E := baseE k x*D
  let e := E+(G-a*D-E)*o
  let p := a*D+e
  let b := N 3*d-e
  let u := G*(p-d)
  let v := N 12*d^2-N 2*e*(a*D+N 3*d)
  let q := denom k a
  floorU k a * D ^ 2 * ((G + b) * (G - p) + u)-
    (G * q - floorG k a * D) * q * (v * (G - p) + N 2 * b * u)

end

def lastExpr (k : Mode) := cost k (.var 0 : Expr) (.var 1) (.var 2)

def lastBox (l r : ℕ) : Region := ⟨⟨l,r,1⟩,unit,unit,unit⟩

theorem lateSlow : checked (lastBox 210 280) (lastExpr slow) = true := by decide +kernel
theorem lateWide : checked (lastBox 174 186) (lastExpr wide) = true := by decide +kernel
theorem lateN₁ : checked (lastBox 186 192) (lastExpr narrow) = true := by decide +kernel
theorem lateN₂ : checked (lastBox 192 198) (lastExpr narrow) = true := by decide +kernel

end Test

end
end SPR.N8.TailPeak
