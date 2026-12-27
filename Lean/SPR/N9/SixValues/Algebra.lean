import SPR.N9.Shift.Chords

/-!
# Two interlaced zeros and two poles

The minors of a matrix of divided differences of a quadratic ratio have a
common numerator. The calculation below avoids derivatives and also works
when one of the two leading coefficients is one.
-/
namespace SPR.N9.SixValues
noncomputable section

/-- Four locations selected from one weak numerator. -/
structure Core where
  r : ℝ
  c : ℝ
  s : ℝ
  d : ℝ
  rc : r < c
  cs : c < s
  sd : s < d

namespace Core

variable (C : Core)

def P (z : ℝ) := (z-C.r)*(z-C.s)
def Q (z : ℝ) := (z-C.c)*(z-C.d)

/-- The divided difference after multiplying through by both denominators. -/
def L (i j : ℝ) :=
  (C.r+C.s-C.c-C.d)*(i*j-C.r*C.s)+(C.c*C.d-C.r*C.s)*(i+j-C.r-C.s)

/-- The resultant, with the sign chosen positive in the interlacing order. -/
def mass := (C.c-C.r)*(C.s-C.c)*(C.d-C.r)*(C.d-C.s)

theorem positive : 0 < C.mass :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr C.rc) (sub_pos.mpr C.cs))
    (sub_pos.mpr (C.rc.trans (C.cs.trans C.sd)))) (sub_pos.mpr C.sd)

theorem cross (i j : ℝ) :
    C.Q i * C.P j - C.P i * C.Q j = (j-i)*C.L i j := by
  unfold P Q L
  ring

private theorem bilinear (A B E i j u v : ℝ) :
    (A*i*u+B*(i+u)+E)*(A*j*v+B*(j+v)+E) -
    (A*i*v+B*(i+v)+E)*(A*j*u+B*(j+u)+E) =
    (j-i)*(v-u)*(A*E-B^2) := by ring

/-- The common mass does not depend on any of the four readings. -/
theorem minor (i j u v : ℝ) :
    C.L i u * C.L j v - C.L i v * C.L j u =
    (j-i)*(v-u)*C.mass := by
  have h := bilinear (C.r+C.s-C.c-C.d) (C.c*C.d-C.r*C.s)
    (-(C.r+C.s-C.c-C.d)*(C.r*C.s)-(C.c*C.d-C.r*C.s)*(C.r+C.s)) i j u v
  unfold L mass
  linear_combination h

end Core

/-- A value together with its location. -/
structure Point where
  t : ℝ
  y : ℝ

namespace Point

def slope (i j : Point) : ℝ := (j.y-i.y)/(j.t-i.t)

def minor (i j u v : Point) :=
  i.slope u * j.slope v - i.slope v * j.slope u

/-- The determinant with rows i,j,k and columns u,v,w. -/
def volume (i j k u v w : Point) :=
  i.slope u * j.minor k v w - i.slope v * j.minor k u w + i.slope w * j.minor k u v

end Point

namespace Core

variable {C : Core} {g : ℝ} {i j : Point}

/-- The same amplitude g is used at every position. -/
structure Reads (C : Core) (g : ℝ) (i : Point) : Prop where
  regular : C.Q i.t ≠ 0
  value : C.Q i.t * i.y = g * C.P i.t

theorem Reads.secant (hi : C.Reads g i) (hj : C.Reads g j) (h : i.t < j.t) :
    C.Q i.t * C.Q j.t * i.slope j = g*C.L i.t j.t := by
  unfold Point.slope
  rw [← mul_div_assoc, div_eq_iff (sub_pos.mpr h).ne']
  linear_combination C.Q i.t*hj.value - C.Q j.t*hi.value + g*C.cross i.t j.t

end Core
end
end SPR.N9.SixValues
