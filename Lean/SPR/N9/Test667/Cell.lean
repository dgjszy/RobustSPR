import SPR.N8.Dyadic.Arithmetic

/-!
# Five dyadic ranges for the final two-height comparison

Only natural operations occur in this module. All rounding directions
and all rejections are proved independently over the reals.
-/

namespace SPR.N9.Test667

open SPR.N8.Dyadic

/-- Consecutive pairs bound d, s, U, A, B in the normalized system. -/
structure Cell where
  t : Nat
  T : Nat
  i : Nat
  I : Nat
  e : Nat
  E : Nat
  a : Nat
  A : Nat
  b : Nat
  B : Nat

namespace Cell

def root : Cell := ⟨0,unit,0,unit,0,2*unit,0,6*unit,0,2*unit⟩
variable (c : Cell)

def m := unit - c.T
def M := unit - c.t
def y := unit - high c.M c.E
def Y := unit - down c.m c.e
def P := c.Y + high c.M c.B

def level := quot unit (c.T + quoHi (28*unit) (21*unit + 12*c.m))
def minimum := quot c.i (unit + high c.P c.i)
def gain := quot c.minimum c.T
def x := quot c.minimum (min unit (high c.T c.A))
def L := max c.a (max c.level c.gain)

def fact := high (unit - down c.t c.b) (unit - down (down c.t c.b) c.x)
def eu := quoHi c.fact (unit + down c.x (quot c.t c.M))
def er := quoHi c.fact (unit + down c.x ((unit - high c.T c.B) +
    quot (down c.t c.y) c.M))

def V := max (c.t - high c.M c.eu) (down c.t (down c.i c.y + c.i - unit))

def base := down (c.L+c.b) (unit-c.I) + down (down c.L c.b) c.i

def left :=
  let k := down (down (down (4*c.L) c.b) c.L) (c.t + down c.m c.i)
  down k (unit-c.I + quot (down c.m c.e) c.Y)

def F := unit - quot (down c.m c.e) (unit + high c.M c.B)
def extra := high (2*c.P) c.I
def den (v : Nat) := unit-c.I + down c.I v
def factor (v : Nat) := unit + quoHi c.extra (c.den v)

def testOne :=
  let h := down c.m c.E
  let margin := c.E - down (unit - c.I) c.L
  0 < c.den h && high (high c.F (c.factor h)) margin ≤ c.L - c.B

def testTwo :=
  let n := high c.M c.E
  let lhs := down (down (c.L-c.B) (c.V+down c.m c.b)) c.y
  let rhs := high (high (high c.B c.F) (high n (c.factor n))) (c.Y + high c.M c.A)
  0 < c.den n && rhs ≤ lhs

def dead : Bool :=
  let g := c.E-c.base
  2*unit ≤ c.b+c.e || c.Y == 0 ||
  unit ≤ c.x || c.A ≤ max c.level c.gain ||
  min c.eu c.er ≤ down c.t c.e ||
  c.E ≤ c.base || high g g ≤ c.left ||
  c.testOne || c.testTwo

end Cell
end SPR.N9.Test667
