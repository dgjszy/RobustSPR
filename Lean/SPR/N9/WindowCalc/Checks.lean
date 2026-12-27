import SPR.N9.WindowCalc.Free

/-!
# Repeated necessary tests and an axis code

Each guard is a necessary inequality. Repetition needs no convergence
argument. The axis code is read in preorder with a zero digit at a leaf.
A failed leaf returns zero, absorbing all unconsumed digits.
-/

namespace SPR.N9.WindowCalc
open Dyadic

def compatible (n b : ℕ) := Nat.ble (mulD (scale + n) b) scale

def costChecks (c : Tile) (h : High) (l : Low) (v : State) :=
  let q := mulD (scale - l.w) h.price
  let den := scale - mulU l.W (mulU c.E c.X)
  let a := pair c h
  let w := mulU (mulU (saving c h l) (scale - l.t)) den
  Nat.ble (mulD (q - scale) (scale - mulU c.X l.c)) (mulU c.Y l.W) &&
    Nat.ble (mulD q c.d) (mulU v.T (c.d + c.Y)) &&
    Nat.ble (mulD (mulD q a) den) (mulU (c.D + c.Y) (mulU l.W a + w))

def pass (c : Tile) (s : State) (h : High) (l : Low) (v : State) : Bool :=
  compatible h.n s.b && Nat.blt scale (50 * (c.R + l.w)) &&
  Nat.blt l.t scale && Nat.ble l.sm s.s &&
  Nat.ble (demand c s h l) (maxV c l) && compatible h.n v.b &&
  Nat.ble l.t v.T && Nat.ble l.sm v.s && costChecks c h l v

def iterate (c : Tile) : ℕ → State → Bool
  | 0, _ => true
  | i+1, s =>
    let h := high c s
    let l := low c s h
    let v := advance c s h l
    pass c s h l v && iterate c i v

def possible (t : Tile) : Bool :=
  let c := t.trim
  c.ordered && iterate c 9 (initial c)

/-- Read a single complete binary subdivision. A nonzero return value
certifies that every visited leaf failed a necessary test. -/
def readTree : ℕ → Tile → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, t, stream =>
    let axis := stream % 8
    let rest := stream / 8
    if axis == 0 then
      if possible t then 0 else rest
    else
      let next := readTree d (t.child axis false) rest
      readTree d (t.child axis true) next

end SPR.N9.WindowCalc
