import SPR.N9.Minor.Packet

/-!
# A quadratic form on the five shifted width coefficients
-/

namespace SPR.N9.Minor

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def rate (x y z e : R) := x + y + z + e * (x * y + x * z + y * z) + e ^ 2 * x * y * z

def sumPow (f : R) : ℕ → R
  | 0 => N 0
  | i + 1 => sumPow f i + f ^ i

def price (j : ℕ) (x y z e : R) :=
  sumPow (N 1 + e) j + rate x y z e * (N 1 + e) ^ j

def edge (x y e : R) := (N 1 + e * x) * (N 1 + e * y)

def fee (j : ℕ) (x y z e : R) :=
  x * y * price j x y z e - edge x y e *
    (if j = 3 then N 1 else if j = 4 then N 3 + N 2 * e else N 0)

def extra (j : ℕ) (x y z e : R) :=
  y * fee j x y z e - (if j = 4 then N 2 * edge x y e else N 0)

/-- The square corrects a mixed term involving the constant and the quadratic. -/
def sqRate (j : ℕ) (y : R) :=
  if j = 0 then y ^ 2 else if j = 2 then N 0 - N 1 else N 0

/-- Ordered coefficient of the nine nonnegative quadratic forms. 
The variable u is the difference of the two smaller inverse distances. -/
def row (i j : ℕ) (x y z e : R) (w : ℕ → R) :=
  let k := price j x y z e
  (if i < 3 then w i * fee j x y z e + w (i + 3) * extra j x y z e else N 0) +
    (if i = 2 then w 6 * N 2 * k else if i = 3 then w 6 * N 3 * (k - N 1) + w 7 * k
      else if i = 4 then w 7 * N 4 * (k - N 1) else N 0) +
    (if i = 0 ∨ i = 2 then w 8 * sqRate i (y - z) * sqRate j (y - z) else N 0)

/-- Select the power of the distance from the first mark to the low odd root. -/
def tracePair (s t m i j : ℕ) (x y z e : R) :=
  if m = 0 then pair s t (i + 1) (j + 1) x y z e
  else if m = 1 then pair s t (i + 1) j x y z e + pair s t i (j + 1) x y z e
  else pair s t i j x y z e

def residual (s t m i j l : ℕ) (x y z e : R) (w : ℕ → R) :=
  N l * tracePair s t m i j x y z e *
    (if i = j then N 1 else N 2) -
    (row i j x y z e w + (if i = j then N 0 else row j i x y z e w))

end

end
end SPR.N9.Minor

