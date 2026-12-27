import SPR.N8.Bounds445.OrderPass

/-!
# Early margin and the third-contact displacement
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def gap := b.a-b.B
def width := mixH b.B b.T
def offset := quot (b.j-b.T) (mixH b.A b.j)
def spread := quot b.offset b.width
def gr := quot b.q (unit-b.b+b.R)
def used := down b.b b.gr
def mult := unit+down b.gap b.gr
def loss := down (b.j-high b.eu b.D) (unit-cap (high b.Z b.H) b.ml)
def cut := max (down b.ml b.offset) (down b.b b.spread)
def mu := unit-max (b.h+b.loss) (b.used+down b.cut b.mult)

def atPole (w x : Nat) := quot (unit-x) (mixH w x)
def angle := down (b.i-b.w) (atPole b.w b.J+atPole b.w b.M)
def alpha := unit-b.angle
def rho := max unit (quot b.i b.B)

def before := quot (down (unit+b.q) (unit-b.w)) (unit-b.w+high b.Z b.q)
def after := unit+quot (down (b.a-b.w) b.offset) (mixH b.w b.T)
def middle := max (quot (unit-b.mu) b.B) (b.gr+quot (down (down b.ml b.offset) b.mult) b.B)
def rate := max (down b.before b.after) (unit+down b.gap b.middle)

def fee := high b.mu b.alpha
def wHi := min b.w (cap (high b.A b.fee) (down b.rho b.rate+b.fee))
def fHi :=
  let price := down b.rate (b.i-b.wHi)
  min b.f (cap (high b.A b.fee) (price+down b.fee (b.A+(b.b-b.wHi))))
def wTop := min b.B (min b.wHi (high b.B b.fHi))

def slope := high b.mu (unit+quoHi b.alpha b.rho)
def rough := b.mu+bound (high b.fHi (unit-down b.mu (unit-b.B))) (unit-b.wTop) (2*unit)
def total := min b.cost (min b.slope b.rough)
def avail := b.wTop+high (b.B-b.wTop) b.mu
def small := bound (high b.A b.avail) (b.A-b.wTop+down b.z b.avail) b.wide
def wideHi := min b.small (high b.B b.total)

def qTop :=
  let den := unit+down b.gap b.spread
  let num := unit-down b.b b.spread
  bound (high (unit-b.b+b.R) num) (down b.b den) b.Q

/-- The two costs keep a common upper bound on w/b. -/
def third : Cell :=
  { b with
    w := b.wTop
    f := b.fHi
    cost := b.total
    wide := if b.alpha == 0 || b.mu == 0 then 0 else b.wideHi
    Q := b.qTop }

end Cell

end
end SPR.N8.Bounds445
