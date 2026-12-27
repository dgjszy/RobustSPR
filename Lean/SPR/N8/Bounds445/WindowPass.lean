import SPR.N8.Bounds445.CubeRoot

/-!
# Cubic window deductions at a common set of interior points
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def theta :=
  let y := quot (unit-b.J) b.J
  min unit (down (unit-cap b.w b.i) (unit+down b.w y))

def speed := cap b.T b.j
def rel := cap b.T b.m
def inv := max (quot b.t b.wide) (quot b.d (high b.mh b.cost))
def pLo := quot b.r (unit+b.r)
def massUnit := down (down (unit+b.r) (sqL b.t)) b.j
def pay := high b.I b.M
def price := high b.L b.wide

/-- The minimum of (1-u)^4/(1-u/J) is attained by clamping
(4J-1)/3 to the tested interval. -/
def minimizer (p : Nat) :=
  max (down p b.t) (min (down p b.T) ((4*b.J-unit)/3))

def gain (p : Nat) :=
  let r := b.minimizer p
  quot (sqL (sqL (unit-(r+1)))) (unit-quot r b.J)

def floor (p : Nat) :=
  let g := down (down keep b.theta) (unit-p)
  let a := down g (unit+down p b.inv)
  quot (down a (b.gain p)) (unit-down b.pLo (down p b.t))

def debit (p : Nat) := quot (b.floor p) (unit-quot (down p b.t) b.M)

def divisor (p : Nat) := down (down (sqL p) p) b.massUnit

def kUpper (p : Nat) :=
  if high p b.speed ≤ 2*b.x then cap (unit-root (b.floor p)) p else unit

def xUpper (p : Nat) :=
  let w := high (high b.price b.pay) (deficit (b.floor p))
  (high p b.speed+bound w (b.divisor p) (2*unit))/2+1

/-- Multiply the lower estimate for λ through by the cost denominator.
This also gives zero when the lower denominator vanishes. -/
def lLower (p : Nat) :=
  let y := unit-high p b.rel
  let a := down (sqL b.m) y
  let d := b.divisor p
  let terminal := high (high b.late (b.m+b.wide)) d
  let window := high (high (high a b.wide) b.pay) (deficit (b.debit p))
  quot (down a d) (terminal+window)

end Cell

end
end SPR.N8.Bounds445
