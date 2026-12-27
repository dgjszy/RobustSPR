import SPR.N8.Horizontal.Common

/-!
# Cubic and quartic Bernstein tests

Use the homogeneous basis X,Y with X+Y=1. The mixed coefficients below
include their binomial multiplicities. The right test uses constant
and linear endpoint values of the three factors individually.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def edge (k h l : Fr) := (k+h*l)^2/((k+h)*(k+l))
def point (i : Bool) (a : Fr) := if i then 1/(3-2*a) else 1/(2-a)

def highest (k h H l u : Fr) :=
  ((edge k h l).lower (edge k H l)).lower ((edge k h u).lower (edge k H u))

def quartic (c t u a b d e : Fr) : Bool :=
  (c * t).valid (a ^ 3 * d) && (c * (3 * t + u)).valid (3 * a ^ 2 * b * d + a ^ 3 * e) &&
  (c * (3 * t + 3 * u)).valid (3 * a * b ^ 2 * d + 3 * a ^ 2 * b * e) &&
  (c * (t + 3 * u)).valid (b ^ 3 * d + 3 * a * b ^ 2 * e) && (c * u).valid (b ^ 3 * e)

def left (i : Bool) (b : Cell) : Bool :=
  let l := point i (b 0).lo
  let u := point i (b 0).hi
  let h := (if i then 9/2 else 4)*u*(1-(b 1).lo*l)^2
  let c := h * highest (b 2).hi ((b 3).lo^2) (b 3).hi l u
  let t := near b
  let v := far b
  let j := (1-loss b)*l
  decide (0 < t.d * v.d * l.d * u.d) &&
    quartic c (1 - t) (1 - v) (1 - (1 - l) * t) (1 - (1 - l) * v) (1 - (1 - j) * t) (1 - (1 -
      j) * v)

def triple (c t u a b d e p q : Fr) : Bool :=
  (4 * t * a ^ 2).valid (c * d * p) &&
    (4 * (u * a ^ 2 + 2 * t * a * b)).valid (c * (e * p + d * q + d * p)) &&
    (4 * (2 * u * a * b + t * b ^ 2)).valid (c * (d * q + e * p + e * q)) &&
    (4 * u * b ^ 2).valid (c * e * q)

def right (b : Cell) :=
  let w := (b 3).lo
  let k := (b 2).lo
  let j := jh b
  let t := 1/(2-w)
  let c := (1-j)*(1+(b 0).lo*k)
  decide (0 < t.d) && triple c t 1 (1 - w * t) (1 - w) (1 - j * t) (1 - j) (1 + k * t) (1 + k)

/-- Terminal labels 5 to 11. The other five digits name the axes. -/
def ok (i : ℕ) (b : Cell) := valid b && match i with
  | 5 => (1:Fr).valid (ml b)
  | 6 => pay b
  | 7 => half b
  | 8 => mid b
  | 9 => right b
  | 10 => left false b
  | 11 => left true b
  | _ => false

end Test

end
end SPR.N8.Horizontal
