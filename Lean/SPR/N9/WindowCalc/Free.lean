import SPR.N9.WindowCalc.Low

/-!
# Two independent lower bounds for b and four for G

Zero numerator in the inverse square tests gives no information.
The lower estimate from the fourth contact includes both unit caps.
-/

namespace SPR.N9.WindowCalc
open Dyadic
variable (c : Tile) (s : State) (h : High) (l : Low)

def massX := hi (mulD (mass c s) c.x) (scale + h.n - mulU c.X (c.P + c.R))

def maxV := scale - mulD l.sm c.x

def need := divD (l.t - l.W₁) (scale - l.t)

def demand := mulD (mulD h.price (divD (l.t - l.W) (scale - l.t))) (massX c s h)

def arcB :=
  let a := need l
  if a == 0 then s.b else
    hi s.b (hi (share a (costU c.D (mulD a c.y)))
      (share c.y (mulU (maxV c l) (scale - c.x))))

def nextB :=
  let a := demand c s h l
  let V := maxV c l
  if a == 0 then arcB c s l else
    hi (arcB c s l) (share c.y (costU (mulU V V) (mulD a V)))

def saving := scale - divD (mulD c.y h.n) (mulU (maxV c l) (scale - c.x))

def budget :=
  let V := maxV c l
  let a := mulD c.y h.n
  lo (V - divD a (scale - c.x)) (divU (costU (mulU V V) a) V)

def fourth (b : ℕ) :=
  let f := scale + divD (mulD (mulD c.gap c.x) b) (scale - mulD c.x b)
  lo scale (lo h.price (mulD (mulD h.price (share (scale - c.X) c.Y)) f))

def pair := pairD c.y h.n

def discount := share (pair c h) (mulU c.D (saving c h l))

def nextG (b : ℕ) :=
  let a := share (mulD h.price c.p) scale
  let d := share (mulD h.price (massX c s h)) (budget c h l)
  hi s.g (hi (hi a d) (hi (discount c h l) (fourth c h b)))

def nextM (g : ℕ) :=
  let v := mulD (scale - c.E) g
  let f := divD (mulD (scale - c.R) (mulD (scale + c.p) v)) (scale + mulU c.p v)
  let a := scale - mulU (divU c.P c.h) (scale - f)
  let d := v + mulD (divD (scale - c.P) (scale - c.r)) (scale - (c.R + v))
  hi h.m (hi a d)

def nextT (g : ℕ) :=
  lo s.T (lo (scale - mulD (scale - l.W) g)
    (scale - mulD (scale - l.W₁) (discount c h l)))

def advance : State :=
  let b := nextB c s h l
  let g := nextG c s h l b
  let T := nextT c s h l g
  let u := lo s.s (c.E + mulU (scale - c.E) T)
  ⟨h.n, b, nextM c h g, h.F, h.a, l.sm, l.c, l.w, l.t, g, u, T⟩

end SPR.N9.WindowCalc
