import SPR.N8.Dyadic.Arithmetic

/-!
# Directed integer bounds for the two Laurent charts
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic

/-- Bounds on i,b,J,δ,H,z and upper bounds on w,P. Bisections only use
the first five coordinates. -/
structure Cell where
  i : Nat
  I : Nat
  b : Nat
  B : Nat
  j : Nat
  J : Nat
  d : Nat
  D : Nat
  h : Nat
  H : Nat
  z : Nat
  Z : Nat
  w : Nat
  P : Nat

namespace Cell
def initial : Cell :=
  ⟨0,unit,0,unit,0,unit,0,unit,0,unit,0,half,2*unit/3+1,2*unit⟩

/-- Upper quotient with an independent integer ceiling even at zero denominator. -/
def limit (n a b : Nat) := if b == 0 then n * unit else min (n * unit) (quoHi a b)

def join (x y : Nat) := unit - down (unit-x) (unit-y)
def meet (x y : Nat) := unit - high (unit-x) (unit-y)
def loss (x y : Nat) := quot (unit-x) (join x y)
def gap (x y : Nat) := (x-y)+(y-x)

variable (r : Cell)

def order : Cell :=
  let i := max r.i r.b
  let B := min r.B (min r.I (unit-r.z))
  let b := max r.b r.z
  let D := min r.D (cap r.J (meet b r.J))
  let j := max r.j (quot (down b r.d) (unit-down (unit-b) r.d))
  ⟨i,r.I,b,B,j,r.J,r.d,D,r.h,r.H,r.z,min r.Z (min B (unit-i)),min r.w B,r.P⟩

def m := unit - high (unit-r.b) r.D
def M := unit - down (unit-r.B) r.d
def t := quot (down r.b r.d) (unit-down (unit-r.b) r.d)
def T := min r.J (cap (high r.B r.D) (unit-high (unit-r.B) r.D))
def v := quot r.t r.J
def V := min unit (cap r.T r.j)
def l := meet r.b r.j
def L := join r.B r.J

def R :=
  let x := loss r.T r.w
  let y := loss r.J r.w
  x+y+down (down (unit-r.Z-r.w) x) y

def early : Cell :=
  let Z := min r.Z (cap unit r.R)
  let H := min r.H (unit-down (r.m-high Z r.H) (r.j-r.T))
  {r with Z := Z, H := H}

def space := unit-down (r.m-high r.Z r.H) (r.j-r.T)
def room := r.space - r.h
def rho := max unit (quot r.i r.B)
def cash := quot (unit-r.room) r.room
def a := unit - r.z

/-- The Laurent contribution can have either sign after combining the
constant and linear terms. -/
def alpha :=
  let y := loss r.J r.w
  unit + high r.I (unit-down (unit-r.w) y) -
    down (r.i-r.w) (y-quoHi unit (unit-r.w))

def rate := quot r.cash r.B + quot unit r.a
def den := down r.rho r.rate + quot r.alpha r.a

def barrier :=
  let n := down r.B r.den
  let d := gap n r.alpha
  let e := down r.B (down (r.rho-unit) r.rate)
  cap (2*high r.B r.alpha) (r.alpha+n+root (down d d+4*down r.alpha e))

def toll := down r.cash r.rho + quot (r.i+down (down r.b r.z) r.alpha) r.a
def fee := limit 3 r.alpha r.toll
def W := min r.w (min r.barrier (cap (high r.B r.fee) (unit+high r.B r.fee)))
def e := min r.fee (limit 3 r.W (down r.b (unit-r.W)))
def slope := unit + quoHi r.alpha r.rho
def F := min (high r.room r.slope)
  (r.room+high (unit-down (unit-r.B) r.room) r.e)

def theta :=
  let u := min (cap r.W r.i) (cap (quoHi r.e (unit+down r.b r.e)) r.rho)
  down (unit-r.W) (unit-high u (unit-down (r.i-r.W) (quot (unit-r.J) r.J)))

/-- Newton iterates are used only to choose a trial denominator. -/
def cubeStep (a x : Nat) := (2*x + quot a (high x x)) / 3
def cubeGuess (a : Nat) :=
  let f := cubeStep a
  let x := if a < unit then half else if a < 8*unit then 2*unit else 3*unit
  f (f (f (f (f x)))) + 1
def cube (a : Nat) :=
  let x := cubeGuess a
  min x (quot a (high x x))

def fifth (a : Nat) :=
  let b := down a a
  down (down b b) a

def factor (y : Nat) := unit + quot (down y y) (4*(unit-y))

def rad (β : Nat) :=
  let x := down r.theta (unit + quot (down β r.d) (high r.M r.F))
  let y := down (down x (unit-β)) (fifth (unit-high β r.T))
  27 * down y (factor (down β r.v))

def sample (β : Nat) :=
  let n := cube (r.rad β)
  let u := 2*unit-high β r.V
  let v := 2*unit-down β r.v
  quoHi (unit + quoHi (unit-n) u - quot (n-unit) v) β

def peak :=
  min (min r.P (unit+r.V))
    (min (min (r.sample (unit/4)) (r.sample half))
      (min (r.sample (11*unit/16)) (r.sample (13*unit/16))))

def gain :=
  let base := quot (unit-r.I) r.I
  let off := unit + down (unit-r.Z-r.B) r.R
  max (max (quot unit r.I) (quot base r.Z))
    (down base (r.R + down (quot r.h (high r.M r.L)) off))

def db :=
  let u := unit+r.l
  let v := unit-2*r.b-r.l
  (down u u-high v v)/4

def top := down (unit-high r.Z (unit-r.t)) (unit-high r.Z (unit-r.j))

def psi :=
  let up := quoHi (high r.D (unit-3*r.i)) r.rho
  let dn := down (down r.d r.b) (3*unit-limit 3 unit r.i)
  high r.M (2*r.peak-unit)+up-dn
def FH := min (high r.F r.H) (high (high r.space r.space) r.slope/4+1)

def pay := r.e + r.D + high r.psi r.F
def allPay := min (high r.pay r.H) (high r.H (r.D+r.e) + high r.psi r.FH)

def left := down (down (down r.gain (unit-high r.Z r.H)) r.l) r.j
def right := high r.FH (unit-r.b)
def budget :=
  let p := r.peak
  cap (4*high r.right (high (high p p) p)) (27*r.left)

def update (k : Nat) :=
  min k (r.peak - quot (down r.left (down r.t r.d)) (high r.right (high k k)))
def k := r.update (min unit r.peak)
def cost :=
  let x := unit + down (unit-r.M) (quot unit r.k-unit)
  down (down (down r.l r.l) r.db) (down x x)

/-- Rationalized upper endpoint of the quadratic comparison for δ. -/
def delta :=
  let v := down r.b r.budget
  let u := down r.budget (unit-r.b)
  min r.D (cap (2*r.budget) (u+root (down u u+4*v)))

def raised :=
  max r.i (max (quot r.cost r.allPay) (quot r.cost (r.cost+high r.Z r.allPay)))
def deposit := max r.h (quot (down r.gain r.cost) r.pay)
def stake := max r.z (quot (down (unit-r.I) r.cost) (high r.I r.allPay))

def narrow : Cell :=
  {r with i := r.raised, h := r.deposit, z := r.stake, D := r.delta, w := r.W, P := r.peak}

def empty : Bool := r.I < r.i || r.B < r.b || r.J < r.j || r.D < r.d ||
  r.H < r.h || r.Z < r.z || r.w == 0 || r.P == 0

def lost : Bool := r.alpha == 0 || r.k ≤ r.v || r.budget ≤ down r.t r.d ||
  high r.I r.pay ≤ down (unit-r.I) r.top || r.allPay ≤ down r.gain r.cost

end Cell
end
end SPR.N9.Pane
