import SPR.N9.PeakCone.Region

/-!
# The common projective forms for both signs of the last secant
-/

noncomputable section
namespace SPR.N9.NearTable

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone PeakCone

inductive Test where
  | cap | excess | low | top | cut | first | second

section
variable {R : Type} [Add R] [Sub R] [Mul R] [NatCast R]

def slopeForm (C m z n E D F B H G O b : R) :=
  H * E * n * b * ((O - b) * F * (C + m) * n - O * z * D * B) - O * O * z * z * z * G * B - O * (O - b) * F * m * n * z * G

def I₀ (C w m n E : R) := (C + w * m) * (C + w) * (C * (n + C + m) + n * E)
def I₁ (C w z m n E : R) := w * z * C * ((C + w) * (n + C + m) + w * E * (C + m))

/-- The first comparison keeps its harmless common factor m. -/
def pairForm (i : Test) (C u m w z n E δ F B H G : R) :=
  let J := I₀ C w m n E
  let K := I₁ C w z m n E
  let I := J + K
  let V := z * I + K * m
  let A := n * H * E * (C + m) * (C + w * m) * I - V * (N 1 - u * w) * δ * m * C * G
  match i with
  | .first => A * (z * I * u * δ * B + J * F * m) - C * V * δ * B * E * E * I * n * H
  | _ => A * J * F - C * K * δ * B * E * E * I * n * H

def form (i : Test) (C u m w : R) :=
  let z := C * u
  let n := z + N 1
  let E := z + m
  let δ := C + N 1
  let D := C - z
  let M := (n + m) * (n + m) + m
  let P := n * M + m * (N 1 + m)
  let F := (N 1 + m) * P
  let B := (N 1 + m) * ((N 1 + m) * M - m * (N 1 + m)) + m * n * E
  let H := (n + m) * P
  let G := (n + m) * ((n + m) * M - m * (N 1 + m)) + m * n * E
  match i with
  | .cap => C * F - u * δ * B
  | .excess => m * (N 1 + m) - D * M
  | .low => slopeForm C m z n E D F B H G δ (N 1)
  | .top => slopeForm C m z n E D F B H G (n * δ) (N 1)
  | .cut => slopeForm C m z n E D F B H G (F + u * δ * B) F
  | _ => pairForm i C u m w z n E δ F B H G

end

def raw (i : Test) := form i (.var 0 : Expr) (.var 1) (.var 2) (.var 3)

def args (C u m w : ℝ) : ℕ → ℝ
  | 0 => C
  | 1 => u
  | 2 => m
  | 3 => w
  | _ => 0

theorem raw_value (i : Test) (C u m w : ℝ) :
    value (args C u m w) (raw i) = form i C u m w := by cases i <;> rfl

end SPR.N9.NearTable
end
