import SPR.N9.SingleCalc.Tile

/-!
# The third and fourth contacts

The third contact gives a quadratic in the square root of q and a
separate bound on σ(1−η). The fourth supplies a lower bound for L and
an upper one for κ via its remaining allowance.
-/

namespace SPR.N9.SingleCalc
open Dyadic

open WindowCalc (cap)

/-- Auxiliary data derived before the fourth contact. -/
structure Early where
  a : ℕ
  A : ℕ
  g : ℕ
  G : ℕ
  c : ℕ
  C : ℕ
  I : ℕ
  X : ℕ
  Q : ℕ
  b : ℕ
  S : ℕ
  e : ℕ
  n : ℕ

def early (v : State) : Early :=
  let a := mulD v.p v.e
  let A := lo scale (mulU v.P v.E)
  let g := scale + mulD v.u (scale - A)
  let G := scale + mulU v.U (scale - a)
  let sd := mulD v.s v.d
  let c := inc (mulU (scale - a) (mulU v.S (scale - v.e)))
    (mulD (scale - a) (scale + v.u) + mulD v.S (scale - v.e))
  let C := scale - divD (mulD (scale - A) sd)
    (mulU (scale - A) (scale + v.U) + mulU v.s v.d)
  let I := lo v.I (divU scale (scale + a))
  let X := lo (lo v.X I) (divU scale g)
  let Q := lo v.Q (sqU (divU (rootU g - rootD (mulD sd (g - scale + sd))) (g + sd)))
  let w := rootD (mulD v.q g)
  let far := divU (sqU (scale - w)) (scale - v.q)
  ⟨a, A, g, G, hi (scale / 2) c, C, I, X, Q, hi v.e w, lo v.S (cap far v.d),
    hi v.e (inc far v.s), mulD v.x (scale - v.M)⟩

def passEarly (v : State) (f : Early) :=
  Nat.blt (mulD v.x f.g) scale && Nat.blt (mulD v.i (scale + f.a)) scale &&
  Nat.blt f.n f.I

/-- Shared fourth contact and the improved second root bound. -/
structure Fourth where
  fac : ℕ
  rem : ℕ
  s : ℕ
  U : ℕ
  bill : ℕ
  tau : ℕ
  bot : ℕ
  B : ℕ
  Q : ℕ
  R : ℕ
  mass : ℕ

def fourth (v : State) (f : Early) : Fourth :=
  let growth := mulD v.x v.h + v.extra
  let fac := mulD (scale + divD (mulD (scale - f.A) v.q) (scale - v.q))
    (scale + divD (mulD (scale - f.A) growth) (scale - v.x))
  let share := divD (mulD v.d f.n) (scale - f.n)
  let rem := 2 * scale - v.e - 2 * share
  let s := hi v.s (divD (mulD v.u fac) rem)
  let U := lo v.U (divU (mulU f.S rem) fac)
  let bill := divD (mulD v.u fac) f.S
  let tau := 2 * scale - v.e - (bill + share)
  let bot := scale - divD (mulD f.g v.q) f.C
  let B := lo f.C (scale - divD (pre s v.d (scale - f.Q)) bot)
  let q := lo f.Q (divU (sqU B) f.g)
  let Q := lo q (divU scale
    (2 * scale + divD (2 * mulD (scale - q) f.a) B + mulD f.a f.n))
  let R := lo (scale / 2) (mulU f.A Q)
  let mass := divU (mulU v.P (lo (mulU Q f.G) (sqU B))) f.c
  ⟨fac, rem, s, U, bill, tau, bot, B, Q, R, mass⟩

def passFourth (v : State) (f : Early) (w : Fourth) :=
  Nat.blt 0 w.rem && Nat.ble w.s f.S && Nat.blt w.s scale && Nat.ble v.u w.U &&
  Nat.blt 0 f.S && Nat.blt 0 w.tau && Nat.blt 0 w.bot && Nat.blt f.b w.B

end SPR.N9.SingleCalc
