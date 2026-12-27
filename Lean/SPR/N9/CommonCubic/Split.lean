import SPR.N9.SecantPins.CrossPrice

/-!
# The sharp opposite-angle bound without division by the travel distance
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

/-- The surplus is a single square, even when the two terms share a limiting zero. -/
theorem scalar {T L G f d u w : ℝ}
    (hf : 0 < f) (hw : 0 ≤ w) (hd : d + f < T * G)
    (he : L * u * G = T * G + (w ^ 2 - 1) * f) :
    d*f < T*u*(L*G^2/(1+w)^2) := by
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  have h := mul_lt_mul_of_pos_right hd (mul_pos hf (sq_pos_of_pos (by positivity : 0 < 1+w)))
  linarith only [h,congrArg (fun a => T*G*a) he,sq_nonneg (T*G-(1+w)*f)]

def width := C.k-C.v
def tilt := 1 + width C/(C.Y-C.k)
def factor := 1 + (C.k-C.x)/(C.Y-C.k)
def radius := Real.sqrt (1+width C * tilt C * excess C)
def maximum := width C * excess C^2 / (1+radius C)^2

theorem wide : 0 < width C := sub_pos.mpr (vk C)
theorem open_gap : 0 < excess C := pos_of_mul_pos_right
  ((ratioD_pos C).trans (ratioD_upper C)) (travel_pos C).le
theorem raised : 0 < factor C :=
  add_pos one_pos (div_pos (sub_pos.mpr C.xk) (sub_pos.mpr C.kY))

theorem sharp :
    ratioD C * fall C C.k C.x < travel C * factor C * maximum C := by
  apply scalar (w := radius C) (gap_pos_k C) (Real.sqrt_nonneg _)
  · have hp := mul_lt_mul_of_pos_left (moving_upper C) (travel_pos C)
    unfold ratioD fall excess travel
    unfold travel at hp
    linarith only [hp]
  have hf : width C * fall C C.k C.x = C.k-C.x := by
    unfold width
    linarith only [fall_eq C (vk C) C.x]
  have hz : 0 < tilt C :=
    add_pos one_pos (div_pos (wide C) (sub_pos.mpr C.kY))
  have hr : radius C ^ 2 = 1+width C * tilt C * excess C :=
    Real.sq_sqrt (add_pos one_pos (mul_pos (mul_pos (wide C) hz) (open_gap C))).le
  rw [hr,add_sub_cancel_left,show width C * tilt C * excess C * fall C C.k C.x =
      width C * fall C C.k C.x * tilt C * excess C by ring,hf]
  unfold tilt factor width travel
  ring

end
end SPR.N9.CommonCubic
