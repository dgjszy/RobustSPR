import SPR.N8.Bounds445.EarlyPass

/-!
# Transferring three early cuts and late spacing to the box
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def span :=
  let x := atPole b.w b.T
  let y := atPole b.w b.J
  x+y+down (down (b.a-b.w) x) y

def zCut₁ := cap unit (down b.span (unit+down keep b.q))
def zCut₂ := cap (unit-down b.span (down keep b.r)) b.span
def zTop := min b.Z (min b.zCut₁ b.zCut₂)

def rCut₁ := bound b.Q (down b.span (unit+down keep b.Q)) b.R
def rCut₂ := bound (unit-down b.span b.z) (down keep b.span) b.R
def qCut := bound (unit-down b.span b.z) (down keep (down b.span b.z)) b.Q
def double (x : Nat) :=
  let u := high (mixH x b.T) (mixH x b.J)
  bound u (down keep (2*unit-u)) slack

def rTop := min (min b.rCut₁ b.rCut₂) (b.double b.w)
def lTop := min (min b.L b.qCut)
  (min (b.double b.I) (bound (min b.rTop (high b.qCut b.zTop)) (unit-b.I) b.L))

def dg := 2*b.i-3*b.w

def chord : Cell :=
  { b with
    Z := b.zTop
    R := b.rTop
    L := b.lTop
    Q := b.qCut
    n := max b.n b.j
    N := min b.N b.M
    m := max (max b.m b.n) (quot b.dg (unit+b.dg)) }

end Cell

end
end SPR.N8.Bounds445
