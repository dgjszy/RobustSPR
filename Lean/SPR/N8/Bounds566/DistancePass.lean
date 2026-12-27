import SPR.N8.Bounds566.EarlyPass

/-!
# Contractions from the gap and the two prices at x
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

/-! ## Intersecting the reciprocal gap caps

Soundness is proved in Cap. -/

def ratioA := quot b.a (unit - b.a)
def side := down b.s (b.g - b.E)
def margin := high b.G (unit - b.s) - down b.side b.ratioA
def w := max (max (b.g - unit) (unit - b.C)) (quot (down (unit + b.u) b.side) b.margin)
def bend := quot b.w (unit - b.n)

def upperD :=
  let n := min b.N unit
  cap (unit - n + high n b.w) (down b.g (unit - n) + b.w)

def closeD : Cell :=
  let D := min b.D b.upperD
  { b with D := D, X := min b.X D }

/-! ## The signed fourth-contact slope estimate

Soundness is proved in Derivative. -/

def gx := high b.G b.X
def ax := down b.a b.x
def ex := down b.e b.x
def allowance := quoHi b.gx (unit - b.gx)
def charge :=
  2 * unit + quot (3 * b.ax) (2 * (unit - b.ax)) + quot (2 * b.ex) (unit - b.ex)
def fourth :=
  if b.gx < unit then
    quot unit (hinge b.m b.M b.allowance b.charge - 3 * b.rx)
  else 0

/-! ## Uniform bounds on the fraction H/M near the singular corner

Soundness is proved in Share. -/

def twice := 2 * high b.M b.X
def invDist := max b.bend (quot (unit - b.X) (unit - b.x + b.twice))
def partialD := quot b.invDist (4 * b.invDist + b.G)
def share := max (max b.partialD b.fourth) (quot b.k b.M)
def updateH : Cell := { b with h := max (max b.h b.k) (down b.m b.share) }

/-! ## Two corner reductions with the early factor cancelled

Soundness is proved in Charge. -/

def cx := down b.c₀ b.x
def front := quot (down (down b.e b.c₀) (down b.x b.x)) (high b.G (unit - b.ex))
def main := quot b.front (unit - b.cx)
def ceiling :=
  4 * (unit - b.cx) + high b.gx b.M + high (2 * b.gx) (unit - b.n)

def multiplier :=
  max (quot b.x (unit - b.x + b.twice)) (quot (down b.x b.bend) (unit - b.x))

def direct :=
  down (down b.front b.multiplier) (max (quot unit b.ceiling) (quot b.share (unit - b.cx)))

def edge :=
  down (down (down b.main b.share) (quot (b.i - b.X) (unit - b.x))) (b.g + b.bend)

/-- Both estimates remain valid on cells whose lower endpoint for p is zero. -/
def cancel : Cell :=
  { b with
    q := max (max b.q b.direct) (quot b.edge b.M)
    m := max b.m (quot b.edge b.Q) }

/-! ## Price paid at the upper odd root and the bound on V

Soundness is proved in Switch. -/

def late := unit + high b.E (b.L + b.N)
def span := down (unit - b.L) (unit - b.N)
def liftU := quot b.u (unit + b.u)
def lambda := quot (down (down b.liftU b.weight) b.span) (high b.S b.late)
def limitT := cap (unit - b.lambda) (unit + b.lambda)

def tighten : Cell :=
  let T := min b.T b.limitT
  let D := min b.D T
  { b with T := T, D := D, X := min b.X D }

/-! ## Amplification of the two prices at x

Soundness is proved in Lift. -/

def factor :=
  let t := unit + quot (down (unit - b.P) b.ex) (unit - b.ex)
  let u := unit + quot (down (unit - b.C) b.x) (unit - b.x)
  down t u

def scale (d : Nat) := unit + quot (b.i - d) (d - b.x)

def boost :=
  let a := down b.factor (b.scale b.D)
  { b with
    M := min b.M (topRoot (cap (high b.P b.C) a))
    p := max b.p (quot (down (down b.m b.m) a) b.C) }

end Cell

end
end SPR.N8.Bounds566
