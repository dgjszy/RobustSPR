import SPR.N9.LowJet.Transfer

/-!
# Differences of the cubic and fifth power with the same two positions
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def m₃ (r x : R) := (N 1 - r * x) ^ 2 * (N 1 - r ^ 2 * x)
def f₅ (x : R) := (N 1 - x) ^ 5
def dm (r b t : R) := r * (N 2 - r * (b + t)) * (N 1 - r ^ 2 * b) +
  r ^ 2 * (N 1 - r * t) ^ 2
def df (b t : R) :=
  let B := N 1 - b
  let T := N 1 - t
  B ^ 4 + B ^ 3 * T + B ^ 2 * T ^ 2 + B * T ^ 3 + T ^ 4

/-- The minus sign is already incorporated into this divided difference. -/
def delta (h b t r Z V : R) :=
  let dn := (Z + V * b - (h - t) * V) * m₃ r b + (h - t) * (Z + V * t) * dm r b t
  dn * f₅ t - (h - t) * (Z + V * t) * m₃ r t * df b t

def weight (b t r : R) := f₅ b * m₃ r t + f₅ t * m₃ r b

def combine (n : ℕ) (h b t r Z V E D e d : R) :=
  N 2 * N n * delta h b t r Z V + h * weight b t r * (N 2 * e * E + d * D)

/-- Clear 6(1-r²) in all three margins, and another factor 2 in the last. -/
def form (n : ℕ) (h y w r e d : R) :=
  let b := y * h
  let t := w * h
  let v := N 1 - r ^ 2
  let U := (N 1 - h) * v + (N 1 - b) * (N 1 - t) * r ^ 2
  let L := (N 1 - N 2 * h + b + b * t * r ^ 2) * v
  let Z := N 6 * (U - L) - N 5 * U * w * r ^ 2
  let E := Z - N 5 * (U - b * v) * w * r ^ 2
  let D := N 2 * Z - N 15 * v * w * r ^ 2
  combine n h b t r Z (N 6 * v) E D e d

end
end
end SPR.N9.LowJet
