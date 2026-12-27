import SPR.N8.Stack.Leaf

/-!
# Three finite coordinates for the short terminal gap
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh tangent)

/-- The fourth coordinate was eliminated using the late payment inequality. -/
def initial : Cell
  | 0 => ⟨1,8,8⟩
  | _ => ⟨0,1,1⟩

def valid (b : Cell) := decide (0 < (b 0).d ∧ 0 < (b 1).d ∧ 0 < (b 2).d)

/-- Upper rounding prevents intermediate products of fractions growing with
the entire depth of the expression tree. The zero-denominator case is unchanged. -/
def up (a : Fr) : Fr :=
  if a.d == 0 then a else ⟨a.n * 4294967296 / a.d + 1,4294967296⟩

def ml (b : Cell) := 1 - (1 - (b 0).lo) * (1 - (b 1).lo^2) / (1 + ql b)
def lh (b : Cell) :=
  let s := (b 2).hi
  up (mh b + rh b * (1 - (1 - s) * (1 - mh b)) /
    (1 + (b 2).lo * rh b * (1 + 13/10/(b 0).hi)))

def zh (b : Cell) := up (1 / (1/lh b + (1/(b 2).hi - 1)))
def yh (b : Cell) := up (1 - 1 / (1 + lh b * (1/(b 2).lo - 1)))
def pl (b : Cell) := (b 1).lo / (1 + (1 - (b 1).lo) * zh b)
def gh (b : Cell) := (1 - pl b)^2 - pl b^2 * (1 - yh b)
def eh (b : Cell) := up (lh b * gh b)
def ah (b : Cell) := (eh b).upper (2 * bh b)

/-- The second rate at the high first rate, with a positive endpoint guard. -/
def joint (b : Cell) :=
  let q := (b 2).hi * (b 1).hi^2 * vl b
  (up (1 - 1/(1 + q))).upper (b 0).hi

def support (b : Cell) (x : Fr) :=
  decide (0 < (b 2).lo.n) && (b 2).lo.valid 1 &&
    tangent (b 0).hi (joint b) x (b 2).lo

def gap (b : Cell) (x : Fr) :=
  up ((eh b - x) / (1 + (1/(b 2).hi - 1) * x))

def inner (b : Cell) (x : Fr) :=
  let i := (qh b * (1 - (b 0).lo) + rh b * gap b x) / ((b 0).lo - gap b x)
  let j := 4 * (b 2).hi * (vh b / (1 + (1 - yh b)/(1 + zh b)))^2
  up ((i.upper j).upper 1)

def delta (b : Cell) := yh b * gh b
def part (b : Cell) := up (rh b * (1 - (b 2).lo) / (1 - delta b))
def limit (b : Cell) := rh b + delta b * part b

def radius (b : Cell) (x : Fr) :=
  let k := (b 1).lo^2
  let rebate := 1 - k / (1 - k) / (1 + zh b)
  up (vh b * (1 + (b 2).hi / ml b * rebate) / (1 + x / lh b / (1 + zh b)))

def width (b : Cell) (x : Fr) :=
  let i := inner b x
  let w := radius b x
  ((w - ql b) * (w + i)).valid (2 * (1 - i) * (1 + ql b) +
    (if decide (0 < (part b).d) then (1 - i - part b)^2 else 0))

def peak (b : Cell) (x : Fr) :=
  let i := inner b x
  let w := radius b x
  let t := i + (1 - i) * (3/5)
  let r := if (2 * rh b).valid (w + ql b) then rl b else ql b
  let c := if decide (0 < w.d) then (w - r)/(w + t) else 1
  i.valid 1 && (part b * (1 + limit b) * (i + limit b) * c).valid ((1 - t) * (t - i) * (t + ql b))

def lower (b : Cell) : ℕ → Fr
  | 0 => 0
  | 1 => ah b / 4
  | 2 => ah b / 2
  | _ => 3 * ah b / 4

def charge (b : Cell) (j : ℕ) := j == 0 || support b (lower b j)

/-- Codes 8–11 and 12–15 specify the lower-rate sample as well as the test. -/
def ok (i : ℕ) (b : Cell) := valid b && match i with
  | 3 => ((b 0).hi + 2 * bh b).valid (1/2)
  | 4 => (b 0).hi.valid (bl b)
  | 5 => (gh b).valid 0
  | 6 => (2 * ((b 0).hi + joint b) + ah b).valid 1
  | 7 => support b (ah b)
  | 0 | 1 | 2 => false
  | j+8 =>
    if j < 4 then charge b j && width b (lower b j)
    else charge b (j-4) && peak b (lower b (j-4))
end
end SPR.N9.ShortGap

