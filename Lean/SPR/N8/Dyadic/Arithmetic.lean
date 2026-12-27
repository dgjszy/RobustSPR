/-!
# Natural operations used in the dyadic certificates

Their real interpretations and directed rounding lemmas are in Base,
Products, Parallel, Root, Scalar and Hinge. The arithmetic here uses
only natural numbers so the table computations need no analysis imports.
-/

namespace SPR.N8.Dyadic

noncomputable section

/-- A common denominator, including when some of the input bounds vanish. -/
def unit : Nat := 1099511627776

def down (a b : Nat) := a * b / unit
def high (a b : Nat) := a * b / unit + 1
def quot (a b : Nat) := a * unit / b
def quoHi (a b : Nat) := a * unit / b + 1

/-- An uncertain denominator discards this estimate when the result
already has the unit upper bound. -/
def cap (a b : Nat) := if b == 0 then unit else quoHi a b

def partialLo (a b c : Nat) := quot (down a b) (high a (unit + c) + b)
def partialHi (a b c : Nat) := cap (high a b) (a + down a c + b)

/-- The iterations only propose a positive denominator. Every positive
choice yields a valid pair of endpoints, including at a zero radicand. -/
def step (a x : Nat) := (x + quot a x) / 2

def guess (a : Nat) :=
  let x := if a < unit / 256 then unit / 32 else unit
  let f := step a
  let y := f (f (f (f x)))
  f (f (f (f y))) + 1

def root (a : Nat) := min (guess a) (quot a (guess a))
def topRoot (a : Nat) := max (guess a) (quoHi a (guess a))

def half := unit / 2

/-- Endpoints for u are selected by the sign of the upper estimate
of the coefficient x − y. -/
def hinge (m M x y : Nat) :=
  if y ≤ x then 4 * unit + high M (x - y) else 4 * unit - down m (y - x)

end
end SPR.N8.Dyadic
