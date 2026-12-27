import SPR.N9.CommonCubic.Read

/-!
# Signed interpolation from the original three positions
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

/-- Positive normalizing product in the ascending order π, δ, γ of reciprocals. -/
def scale := (first C+last C)*(first C+middle C)*(middle C-last C)

def early := -(middle C-last C)*raw C C.π (-first C)
def late := (first C+middle C)*raw C C.δ (last C)
def inner := -(first C+last C)*raw C C.γ (middle C)

theorem separated : last C < middle C :=
  one_div_lt_one_div_of_lt (sub_pos.mpr C.vγ)
    (sub_lt_sub_right ((γN C).trans C.Nδ) _)

theorem scale_pos : 0 < scale C :=
  mul_pos (mul_pos (add_pos (left_pos (πv C)) (right_pos (vδ C)))
    (add_pos (left_pos (πv C)) (right_pos C.vγ))) (sub_pos.mpr (separated C))

/-- Only the true axes and contact locations occur in this interpolant. -/
def rebuilt (z : ℝ) :=
  scale C * (z+first C)*(z-last C)*(z-middle C) -
    early C*(z-last C)*(z-middle C) - late C*(z+first C)*(z-middle C) -
    inner C*(z+first C)*(z-last C)

private theorem identity (a b m c d j z : ℝ) :
    (a+b)*(a+m)*(m-b) * ((z+c)*(z-d)*(z-j)) =
    (a+b)*(a+m)*(m-b) * (z+a)*(z-b)*(z-m) -
    (-(m-b)*((-a+c)*(-a-d)*(-a-j)))*(z-b)*(z-m) -
    ((a+m)*((b+c)*(b-d)*(b-j)))*(z+a)*(z-m) -
    (-(a+b)*((m+c)*(m-d)*(m-j)))*(z+a)*(z-b) := by
  ring

theorem reconstruct (z : ℝ) : scale C * pulse C z = rebuilt C z := by
  rw [rebuilt,early,late,inner,read_first,read_last,read_middle,scale]
  exact identity _ _ _ _ _ _ _

/-- This second measurement uses the contact derivative at v. -/
def sumRoot :=
  left C.K C.v - left C.i C.v + SPR.N8.Middle.slope (E C) C.v + 1/C.v +
    left C.ξ C.v - right C.N C.v - SecantPins.g C C.v

theorem trace_eq :
    sumRoot C = right C.d C.v + right C.j C.v - left C.c C.v := by
  have h := at_pin C
  unfold SecantPins.f at h
  unfold sumRoot
  linarith only [h]

theorem joint :
    scale C * (sumRoot C + first C - last C - middle C) =
      early C + late C + inner C := by
  rw [early,late,inner,read_first,read_last,read_middle,scale,trace_eq]
  unfold pulse
  ring

end
end SPR.N9.CommonCubic
