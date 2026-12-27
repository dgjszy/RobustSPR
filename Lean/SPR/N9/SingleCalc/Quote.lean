import SPR.N9.SingleCalc.Middle

/-!
# Lower bounds on the two bills

The two bills share one unknown v. The first floor of the fifth bill
is independent of Z. The second one must still be multiplied by 1−Z.
-/

namespace SPR.N9.SingleCalc
open Dyadic

def residue (t G R c e : ℕ) :=
  divD (mulD (compD G t) (compD R t)) (mulU (compU c t) (compU e t))

structure Quote where
  first : ℕ
  second : ℕ
  a : ℕ
  b : ℕ
  z : ℕ
  extra : ℕ
  prod : ℕ
  room : ℕ

def quote (v : State) (f : Early) (w : Fourth) (l : Ceiling) (p : Volume)
    (h : Charges) (i : ℕ) : Quote :=
  let chi := divD (compD w.R v.x) (compU f.c v.x)
  let base := mulD chi (hi (inc (f.G - scale) (divD scale l.T - scale)) (scale - l.rat))
  let alt := fun t => residue t f.G w.R f.c scale
  let F := hi base (lo (alt v.x) (alt l.T))
  let first := divD (mulD F (hi scale (mulD v.i (bend l.T v.d)))) l.den
  let second := divD (mulD F v.i) (post l.k (scale - p.m) l.den)
  let late := fun t => residue t f.G w.R f.c v.e
  let prod := mulD h.premium (lo (late v.x) (late f.X))
  let b := divD (mulD prod (i - f.X)) f.X
  let extra := divD (pre prod p.z (i - f.X)) w.mass
  let a₀ := mulD prod (hi scale (divD (i - v.x) (l.T - v.x)))
  let a := hi a₀ (divD (mulD (pre h.premium (i - f.X) f.g) chi) (compU v.e v.x))
  let z := hi p.z (inc (5 * w.mass) b / 6)
  ⟨first, second, a, b, z, extra, prod, lo scale (mulU (scale - h.h) (scale - p.K))⟩

end SPR.N9.SingleCalc
