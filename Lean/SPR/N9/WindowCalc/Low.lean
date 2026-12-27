import SPR.N9.WindowCalc.High

/-!
# Early readings and the third contact

The same bound w controls c, the small share W and the third price.
All caps on a quotient are backed by independent unit bounds.
-/

namespace SPR.N9.WindowCalc
open Dyadic

variable (c : Tile) (s : State) (h : High)

def upperU :=
  let m := lo scale h.B
  let u := cap (s.s - mulD m c.r) (h.B + mulD m (c.p - c.r))
  let a := scale + c.p + mulD c.r (h.B - scale) - mulU c.R (scale - h.B)
  lo s.w (lo u (cap s.s (mulD h.B a)))

def upperC (w : ℕ) := lo (lo c.P s.s) (c.R + mulU (c.P - c.R) w)

def weakShare (j : ℕ) :=
  let v := divD (mulD j (mulD (lo scale h.B) c.r)) s.s
  cap (j - v) (scale - v)

def discounted (W j : ℕ) :=
  lo W (cap (mulU W (scale - mulD s.sm c.x)) (scale - mulU j c.x))

def lowerThird (w : ℕ) :=
  let a := mulD (mulD (lo scale h.B) c.r) (c.r + mulD w (c.p - c.r))
  let q := divD (mulD h.price (scale - w)) (scale - divD a (mulU s.s s.s))
  divD (mulD q c.d) (c.d + c.Y)

structure Low where
  w : ℕ
  c : ℕ
  W : ℕ
  W₁ : ℕ
  t : ℕ
  sm : ℕ

def low : Low :=
  let w := upperU c s h
  let j := upperC c s w
  let W := weakShare c s h j
  let r := lowerThird c s h w
  let t := hi s.t (r + divD (c.p - c.E) (scale - c.E))
  let sm := hi s.sm (hi (c.e + mulD (scale - c.e) t) (c.p + mulD (scale - c.E) r))
  ⟨w, j, W, discounted c s W j, t, sm⟩

end SPR.N9.WindowCalc
