import SPR.N8.Bounds566.DistancePass

/-!
# Contractions from the combined price and complete pass
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

/-! ## Two endpoint checks for the inverse gain on a closed interval

Soundness is proved in Gain. -/

def single (y t : Nat) :=
  let r := down (unit - high b.R t) (unit - high b.G t)
  let s := high (unit - down b.c₀ t) (unit - down y t)
  quot r s

def gain (y t : Nat) :=
  if high b.G t < unit then min (b.single y b.x) (b.single y t) else 0

def F := b.gain b.e b.X
def chi := b.gain unit b.T
def alpha := down b.share b.F

/-! ## The alternative gain bound when g is close to one

Soundness is proved in Thin. -/

def risk := high (high (high (high b.S (unit + b.U)) (unit - b.a)) b.late)
  (unit - b.lambda)
def safety := down (2 * b.weight) b.span
def growth := unit + quot (down (b.c₀ - b.R) b.x) (unit - b.cx)
def thin := down b.growth (unit - cap b.risk b.safety)
def priceV := quot (down (max b.chi b.thin) (unit + b.i)) b.late

/-! ## Reciprocal gap and first-leg price contractions

Soundness is proved in FirstPay. -/

def bill := down b.alpha (b.scale b.D)
def credit := down b.bill b.z

def firstPay : Cell :=
  let d := b.x + quot (down (down (b.i - b.X) b.alpha) b.z) b.mu
  let i := b.x + cap (high (b.D - b.x) b.mu) (down b.alpha b.z)
  { b.pay b.credit with
    M := min b.M (cap b.mu b.bill)
    d := max b.d d
    I := min b.I i }

def gapD := quot (b.d - b.N) (high (unit - down b.g b.d) (unit - b.n))
def threshold :=
  unit + down (unit - cap b.E b.g) (down (unit + b.u) b.gapD + b.ratioA)
def rebate : Cell := { b with S := min b.S (cap unit b.threshold) }

/-! ## The reference point for the two price tests

Soundness is proved in Target. -/

def length := unit - cap b.X (min b.i b.T)
def height := down b.alpha (b.scale b.T)

def tightenZ :=
  let r := cap (high (3 * b.mu) (unit - b.length)) (down b.height b.length)
  max b.z (quot (unit - r) (4 * unit))

/-! ## An explicit supporting line with integer coefficients

Soundness is proved in Combined. -/

def room := min (high (unit - b.h) (unit - b.k)) unit
def piece := down b.height b.tightenZ
def slopeV := down (down b.priceV b.room) b.length
def lean := min b.slopeV (quot b.piece (unit - b.length))
def mean := root (down b.slopeV b.lean)
def sum := down b.priceV (unit - b.room) + b.piece + 2 * b.mean - b.lean
def joint : Cell := { b.pay b.sum with z := b.tightenZ }

/-! ## A full pass of the interval estimates

Soundness is proved in Pass. -/

/-- First use the slope and the joint even and odd spacing estimates.
The upper bounds for D and V can then be intersected separately. -/
def prep (b : Cell) : Cell :=
  b.first.early.slope.order.fees.tests.even.spread.back.closeD.tighten.boost.back

/-- All price estimates are recomputed after each change of the cell. -/
def step (b : Cell) : Cell :=
  b.prep.updateH.cancel.firstPay.rebate.joint

end Cell

end
end SPR.N8.Bounds566
