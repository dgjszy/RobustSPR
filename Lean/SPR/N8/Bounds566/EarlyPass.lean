import SPR.N8.Bounds566.State

/-!
# Contractions from early roots and joint spacing
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

/-! ## Bounds for a, g and the first switch

Soundness is proved in Coordinates. -/

def a := down b.p b.e
def aHi := high b.P b.E
def g := unit + down b.u (unit - b.aHi)
def G := unit + high b.U (unit - b.a)
def r := down b.a b.q
def R := high b.aHi b.Q
def gap := unit - b.E
def arc := down b.s b.gap
def Arc := high b.S (unit - b.e)
def weight := unit + quot (down (unit - b.aHi) b.q) (unit - b.q)
def smallC := unit - partialHi (unit - b.a) b.Arc b.u
def largeC := unit - partialLo (unit - b.aHi) b.arc b.U

/-- Direct contractions from the ordering and the harmonic formula for c. -/
def first : Cell :=
  { b with
    s := max b.s b.u
    U := min b.U b.S
    c := max (max b.c b.e) b.smallC
    C := min b.C b.largeC }

/-! ## Early reductions by the root ratio and the chord

Soundness is proved in ChordCaps. -/

def byPair := cap unit (2 * unit + quot (down (2 * (unit - b.Q)) b.a) b.C)

def denom := root b.g + root (down b.arc (b.g - unit + b.arc))
def byArc :=
  let q := cap (unit - b.arc) b.denom
  high q q

def far :=
  let x := unit - root (down b.g b.q)
  quoHi (high x x) (unit - b.q)

/-- Reduction of q, the switch parameter and the first true odd root. -/
def early : Cell :=
  { b with
    Q := min (min b.Q b.byPair) b.byArc
    S := min b.S (cap b.far b.gap)
    e := max b.e (unit - cap b.far b.s) }

/-! ## Updating the early ratios from a common payment

Soundness is proved in Payment. -/

def c₀ := max b.c half
def mu := quoHi (high (high b.Q b.P) b.G) b.c₀

def pay (v : Nat) : Cell :=
  let w := down v b.c₀
  { b with
    q := max b.q (quot w (high b.P b.G))
    p := max b.p (quot w (high b.Q b.G)) }

def bySlope :=
  cap unit (unit + quot (b.g - b.E) (high b.E (unit - b.s)))

def slope : Cell :=
  if high b.G b.Q ≤ down b.e b.e then
    { b with Q := min b.Q b.bySlope }
  else b

/-! ## Contact ordering and the two late reciprocal roots

Soundness is proved in Order. -/

/-- Forward use of the two exact distances N and κ. -/
def order : Cell :=
  let I := min b.I (cap unit (unit + b.a))
  let T := min (min b.T I) (cap unit b.g)
  let D := min b.D T
  let X := min b.X D
  let m := max (max b.m b.k) b.h
  let L := min b.L (high X (unit - b.k))
  { b with
    I := I, T := T, D := D, X := X, m := m, i := max b.i b.x
    L := L
    N := min (min b.N L) (high X (unit - m))
    n := max b.n (down b.x (unit - b.M)) }

/-- The same identities give a converse bound when X has moved
away from the zero face. -/
def back : Cell :=
  let k := max b.k (unit - cap b.L b.x)
  let m := max (max b.m k) (unit - cap b.N b.x)
  { b with k := k, m := m, z := max b.z m }

/-! ## Charging both late roots in the slope estimate

Soundness is proved in Fees. -/

def toll := quot (down b.u b.weight) b.S
def debit := quot (down b.gap b.n) (unit - b.n)
def budget := unit - 2 * b.debit

def fees : Cell :=
  let N := cap unit (unit + quot (2 * b.gap) (unit - b.toll))
  let L := cap unit (unit + quot b.gap (unit - (b.toll + b.debit)))
  { b with
    s := max b.s (quot (down b.u b.weight) b.budget)
    U := min b.U (cap (high b.S b.budget) b.weight)
    N := min b.N N
    L := min b.L L }

/-! ## A finite family of test points above the second weak root

Soundness is proved in Sample. -/

/-- Each sample uses t = upper(g) + j / 100, rounded upwards in
the common scale. The choice of j has no role in soundness. -/
def sample (j : Nat) :=
  let v := j * unit / 100 + 1
  let t := b.G + v
  let w := high (high b.mu b.budget) (high (t - b.c₀) (t - unit))
  quot (unit - cap w (down (t - b.R) v)) t

def tests : Cell :=
  let x := max (max (b.sample 3) (b.sample 9)) (b.sample 20)
  let y := max (max (b.sample 40) (b.sample 75)) (b.sample 125)
  { b with i := max b.i (max x y) }

/-! ## The two even spacing tests and the reciprocal endpoints

Soundness is proved in Spacing. -/

def spacing (x : Nat) :=
  quot (down b.a (down x x)) (high (unit - down b.a x) (unit - x))

def rx := b.spacing b.x
def ri := b.spacing b.i

def fromI :=
  let t := max (root b.ri) (quot b.ri (unit - quot b.n b.I))
  unit - cap (high b.I (unit - t)) b.x

def even : Cell :=
  let z := max (max (quot b.rx b.M) (root b.rx)) b.fromI
  { b with
    m := max b.m b.rx
    N := min b.N (high b.I (unit - b.ri))
    z := max b.z z }

/-! ## Using the odd spacing and last-root estimates

Soundness is proved in Spread. -/

def base := max b.g (quot unit b.I)
def next := b.base + b.gap
def after := b.base - b.E
def twoLate := unit + quot (down b.after b.n) (unit - down b.next b.n)
def outer := down (root (down b.gap b.x)) (unit - b.X)

def spread : Cell :=
  let y := b.outer
  let k := cap unit (b.base + down b.gap b.twoLate)
  let n := cap unit (b.next + root (down b.gap b.after))
  { b with
    L := min b.L k, N := min b.N n
    z := max b.z (quot (2 * y) (2 * unit + 3 * y)) }

end Cell

end
end SPR.N8.Bounds566
