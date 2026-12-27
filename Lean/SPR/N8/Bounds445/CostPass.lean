import SPR.N8.Bounds445.WindowPass

/-!
# Positive and negative projection estimates for the price ceiling
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

/-- For a possibly small positive projection use U/V ≤ 1/√V.
When x is bounded away from zero the other estimate uses 1+v/x. -/
def base :=
  if b.pos then
    if b.x > 0 then 2*unit+2*quoHi b.speed b.x
    else if root b.v > 0 then 2*b.K+b.speed+2*quoHi b.T (root b.v)
    else 0
  else 2*b.K+b.speed

def boost :=
  let t := if 3*b.i < unit then b.T else b.t
  b.base+quoHi t b.i-(unit+3*t)

def raw (d : Nat) := d+high (high (unit-down (unit-b.B) d) b.cost) b.boost

def height := quoHi b.f (unit-b.w)
def roof := b.height+max (b.raw b.d) (b.raw b.D)

def money := min (high b.width b.roof) (b.T+high b.width b.height+high b.wide b.boost)

def weight :=
  let c := max b.q (min unit b.Q)
  quot (sqL (unit+c)) c

def gainX := mixL b.a (quot b.t b.K)
def gainY := mixL b.a b.j

def valueA :=
  let e := if b.pos then mixL b.a b.u else b.a-high b.Z (topRoot b.V)
  quot (sqL e) b.N

def firstCost :=
  let p := quot (unit-b.I) b.I
  let q := quot (unit-b.B) (unit-b.B+b.R)
  let f := quot (down (sqL b.gainX) b.gainY) b.A
  down (down (down p q) b.weight) (down f b.valueA)

def valueB :=
  let x := quot (sqL (mixL b.b b.u)) b.N
  let y := quot (sqL b.b+down (sqL (unit-b.B)) b.v) b.N
  max x (y+2*down (down b.b (unit-b.B)) b.x)

def gainB := mixL b.b (quot b.t b.K)
def correction := unit+down (down (unit-b.B) b.d) (quot unit b.K-unit)
def full := quot (down (down (unit-b.B+b.r) b.valueB) b.el) b.I
def fromB₁ := quot (down b.full (sqL b.gainB)) (high b.B b.money)
def fromB₂ := quot (down b.full (sqL b.correction)) (high b.mh b.roof)

def per := down b.valueB (sqL b.correction)
def paid := down b.per (sqL b.el)
def charge := max (quot unit b.I) (quot (unit-b.I) (high b.I b.Z))
def ceiling := high b.H b.roof

def jUpper :=
  let rad := b.ceiling
  let den := down b.charge b.per
  cap (topRoot (cap rad den)-b.b) (unit-b.b)

def secondCost : Cell :=
  if b.pos then
    { b with
      l := max b.l (max b.fromB₁ b.fromB₂)
      h := max b.h (quot (down b.charge b.paid) b.roof)
      z := max b.z (quot (down (unit-b.I) b.paid) (high b.I b.ceiling))
      i := max b.i (quot b.paid b.ceiling)
      J := min b.J b.jUpper }
  else b

end Cell

end
end SPR.N8.Bounds445
