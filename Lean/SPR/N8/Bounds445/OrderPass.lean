import SPR.N8.Bounds445.State

/-!
# Order, first-root ratios and the change of scale to δ
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def a := unit-b.Z
def A := unit-b.z

/-- Both parameterizations refer to the same first position. -/
def order : Cell :=
  { b with
    i := max b.i b.b
    b := max b.b b.z
    I := min b.I b.A
    B := min b.B b.I
    r := max b.r (max (down b.z b.q) (down (unit-b.I) b.l))
    R := min b.R (min (high b.Z b.Q) (high (unit-b.i) b.L))
    J := min b.J (min b.N b.M)
    n := max b.n b.j
    N := min b.N b.M
    m := max b.m b.n
    w := min b.w (min b.B (b.A/2 + 1)) }

def Zcut := min b.Z (min (min b.B (unit-b.i)) (cap b.R b.q))

/-- Use r and the two ratios in both directions. -/
def ratios : Cell :=
  { b with
    z := max b.z (quot b.r b.Q)
    Z := b.Zcut
    l := max b.l (quot b.r (unit-b.i))
    L := min b.L (bound b.R (unit-b.I) b.Q)
    q := max b.q (max b.l (quot b.r b.Zcut))
    Q := bound b.R b.z b.Q }

def tLo := max b.t (quot (down b.b b.d) (unit-down (unit-b.b) b.d))
def tHi := min b.T (min (high b.J b.K) (cap (high b.B b.D) (unit-high (unit-b.B) b.D)))

/-- The maps between T and δ are monotone in each argument. -/
def times : Cell :=
  { b with
    t := b.tLo
    T := b.tHi
    j := max b.j (quot b.tLo b.K)
    k := max b.k (quot b.tLo b.J)
    d := max b.d (quot b.tLo (mixH b.B b.tLo))
    D := min b.D (cap b.tHi (mixL b.b b.tHi)) }

def el := mixL b.b b.j
def eu := mixH b.B b.J
def ml := max (unit-high (unit-b.b) b.D) (quot b.b (mixH b.b b.J))
def mh := unit-down (unit-b.B) b.d
def roomLo := down b.ml b.el
def roomHi := high b.mh b.eu

def sumH := unit-b.b+high b.Z b.q
def fromH := quot (down b.h (unit-b.B)) (b.roomHi-down b.z b.h)
def toH := quot (down b.q b.roomLo) b.sumH
def byH := bound (high b.H (unit-b.b)) (b.roomLo-high b.Z b.H) b.Q

def first : Cell :=
  { b with h := max b.h b.toH, q := max b.q b.fromH, Q := b.byH }

end Cell

end
end SPR.N8.Bounds445
