import SPR.N8.Dyadic.Arithmetic

/-!
# A deterministic four-coordinate dyadic subdivision
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic

/-- Upper H, lower and upper D, B, Γ, b, ξ, in that order.
The lower endpoint for H is always one half. -/
structure Cell where
  h : Nat
  d : Nat
  D : Nat
  l : Nat
  R : Nat
  t : Nat
  T : Nat
  a : Nat
  c : Nat
  x : Nat
  y : Nat

namespace Cell
def root : Cell := ⟨unit,half,unit,half,unit,0,unit,0,unit,0,unit⟩
variable (b : Cell)

/-- Intersect using the strict physical order. -/
def order : Cell :=
  let R := min b.R b.D
  let h := min b.h R
  ⟨h,max b.d b.l,b.D,b.l,R,b.t,min b.T h,b.a,min b.c b.y,max b.x b.a,b.y⟩

def k := max b.l (2 * b.l - b.T)
def g := unit + b.l + (half - b.T)

def z :=
  let den := quot unit (unit - b.a) + quot b.d (unit - down b.d b.a) +
    quot b.k (unit - down b.l b.a)
  min unit (cap unit den)

/-- Estimate Y and s using the upper b endpoint, with no division by 1-c. -/
def base := quot (down (unit - b.c) b.d) (unit - down b.d b.c) +
  quot (down (unit - b.c) b.k) (unit - down b.l b.c)
def s := min unit (b.c + quoHi (unit - b.c) (unit + b.base))
def top := min b.y b.s
def first (w : Nat) := quoHi w (unit + down b.g w)
def e := max (b.x - b.c) (b.x - b.first b.x)
def B := min b.R (quoHi unit (unit + b.e))
def η := b.first b.top
def p := min unit (quoHi (b.top + b.z) (unit + (b.top - min b.c b.η)))

def τ := unit - cap (2 * b.h - unit) b.t
def m := quot b.t b.h + quot b.t b.D
def r := min unit (quoHi (unit + quoHi b.τ (unit + down b.m b.τ)) (unit + b.τ))
def prod := min unit (high b.p b.r)

/-- A lower bound from the second contact. A zero numerator gives the trivial bound. -/
def gap := b.a - b.η
def correction :=
  let w := down (down (down half (unit + b.e)) (unit - high b.c b.B))
    (unit - high b.c b.T)
  quot (down (down w b.gap) b.gap) (high (high (high b.D b.r) b.c) (2 * b.c + b.z))
def intensity := max b.base (down b.d b.correction)

def rate :=
  let v := down b.intensity b.x
  down (down (quot v (unit + v)) (unit + b.e))
    (unit + quot (down b.d b.e) (unit - down b.d b.x))
def upper := min b.D (unit - down (down (unit - b.h) (unit - b.B)) b.rate)
def height := min b.h (high b.upper b.prod)
def θ := unit - quot half (high b.upper b.prod)
def line :=
  high b.s (cap b.z (b.z + down (unit - high half b.s) b.x)) +
    high b.θ (2 * unit - b.a)

def need :=
  let den := unit - high b.l b.s
  if den == 0 then b.l
  else b.l + quot (unit - b.l) (unit + quoHi (high half b.line) den)

def narrow : Cell :=
  ⟨b.height,max b.d b.need,b.upper,b.l,b.B,b.t,b.T,b.a,b.c,b.x,b.top⟩
def step := b.order.narrow

def empty : Bool := b.h ≤ half || b.D < b.d || b.R < b.l || b.T < b.t ||
  b.c < b.a || b.y < b.x

end Cell

end
end SPR.N9.SixBox
