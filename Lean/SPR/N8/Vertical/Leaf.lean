import SPR.N8.Horizontal.Leaf

/-!
# The eight terminal tests of the vertical cover

Axes 0–4 are a, η, k, w and τ. The products in right4 include the
binomial coefficients of the two polynomials.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (valid point highest near far oh ml zl zh sl sh)

def initial : Cell
  | 1 => ⟨0,5,6⟩
  | 2 => ⟨0,5,1⟩
  | _ => ⟨0,1,1⟩

def height (b : Cell) := 2+2*(b 3).hi^2+(b 2).hi*(1+oh b)

def pay (b : Cell) :=
  let m := ml b
  let g := (1-(b 1).hi)*m+(b 2).lo*(b 4).lo*((b 0).lo+(b 1).lo)
  (zh b ^ 2 * height b).valid (m * g)

def small (b : Cell) :=
  let g := sh b/(b 2).lo
  (b 1).hi * (b 4).hi * (3 + 3 * g + g ^ 2 + (b 3).hi ^ 2 * height b / (b 2).lo ^ 2) / (1 -
      (b 0).hi)

def half (b : Cell) :=
  let t : Fr := 1/2
  let c := (1-sh b*t)^3*(1+(b 2).lo*t)*(1+(b 0).lo*(b 2).lo)
  ((1 - 1 / small b * t) ^ 2).valid (t * (1 - (b 3).hi ^ 2 * small b) * c)

def imag (b : Cell) :=
  let q := (b 2).hi/(b 3).lo
  let z := zh b
  let j := (6*z)^2
  let a := (1+(6*q)^2)*(1+(6*oh b*q)^2)
  let c := (6+2*z+2*q*(1+oh b))*(1+j)*(1+j/2)
  (((1 : Fr) / 36 + z ^ 2) * (a + c)).valid 1

def right4 (c t a b d e p q m n : Fr) : Bool :=
  (4 * t * a ^ 2 * m).valid (c * d ^ 3 * p) &&
  (4 * ((a ^ 2 + 2 * t * a * b) * m + t * a ^ 2 * n)).valid (c * (3 * d ^ 2 * e * p + d ^ 3 * q)) &&
  (4 * ((2 * a * b + t * b ^ 2) * m + (a ^ 2 + 2 * t * a * b) * n)).valid (c * (3 * d *
      e ^ 2 * p + 3 * d ^ 2 * e * q)) &&
  (4 * (b ^ 2 * m + (2 * a * b + t * b ^ 2) * n)).valid (c * (e ^ 3 * p + 3 * d * e ^ 2 * q)) &&
  (4 * b ^ 2 * n).valid (c * e ^ 3 * q)

def right (b : Cell) :=
  let w := (b 3).lo
  let k := (b 2).lo
  let s := sh b
  let t := 1/(2-w)
  let τ := (b 4).lo
  decide (0 < t.d * s.d) && s.valid 1 &&
    right4 (1 + (b 0).lo * k) t (1 - w * t) (1 - w)
    (1 - s * t) (1 - s) (1 + k * t) (1 + k) (1 - τ * (s * t)) (1 - τ * s)

def yCost (j l u t : Fr) := (1+j*u/8)*(1-t)+l/8*t

def left (b : Cell) (l u h : Fr) :=
  let j := (b 0).hi.upper (b 1).hi
  let t := near b
  let v := far b
  let a := 1-(1-l)*t
  let d := 1-(1-l)*v
  let c := h*highest (b 2).hi ((b 3).lo^2) (b 3).hi l u /
    (1 + (b 0).lo * (b 2).lo * (b 1).lo * (b 4).lo)
  decide (0 < t.d * v.d * l.d * u.d) &&
    Horizontal.Test.quartic c (yCost j l u t) (yCost j l u v) a d a d

def adaptive (i : Bool) (b : Cell) :=
  let l := point i (b 0).lo
  let u := point i (b 0).hi
  left b l u ((if i then 9 / 2 else 4) * u * (1 - (b 1).lo * l) ^ 2)

def fixed (b : Cell) :=
  let l := 1/(2-(b 1).lo)
  left b l l ((1 - l * (b 0).lo) ^ 2 * (1 - l * (b 1).lo) ^ 2 / ((1 - l) * (1 - (b 0).hi)))

/-- The candidate tree can only choose one of these sufficient conditions. -/
def ok (i : ℕ) (b : Cell) := valid b && match i with
  | 5 => (1:Fr).valid (ml b)
  | 6 => pay b
  | 7 => half b
  | 8 => imag b
  | 9 => right b
  | 10 => adaptive false b
  | 11 => adaptive true b
  | 12 => fixed b
  | _ => false

end Test

end
end SPR.N8.Vertical
