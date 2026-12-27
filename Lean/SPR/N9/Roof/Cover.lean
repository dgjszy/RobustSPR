import SPR.N9.Roof.Difference

/-!
# One common factor pays the affine slope on either side of one
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem cover :
    min 1 P.e * (1/F.B + F.s/(F.u*F.k) + F.s/(F.v*F.k) - F.s/(C.N*P.e)) ≤
      F.s*C.diff + (1/(2*P.G) - 1/(2*P.T)) := by
  have ht := P.tp
  have hb := F.bp
  have he := P.ep
  have hg := C.pos
  rw [correction]
  refine le_trans ?_ (add_le_add (residual (C := C)) le_rfl)
  have hr := refund (C := C) (P := P)
  rcases le_total P.e 1 with h|h
  · rw [min_eq_right h]
    have hv : P.e*(1/(C.g*P.e)) = 1/C.g := by field_simp
    have hu := mul_le_mul_of_nonneg_left hr he.le
    have ha : (1+P.e)/(2*P.T) ≤ 1/F.B := by
      field_simp
      linarith only [F.bp',F.pa,F.ai,F.io,p.tolt,mul_le_of_le_one_right hb.le h]
    have hk := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h)
    rw [show (1-P.e)*((1+P.e)/(2*P.T)) = -((P.e^2-1)/(2*P.T)) by ring] at hk
    have hd := add_pos (div_pos F.sp (mul_pos F.up F.kp)) (div_pos F.sp (mul_pos F.vp F.kp))
    linarith only [hk,hv,hu,mul_le_of_le_one_left hd.le h]
  · rw [min_eq_left h,one_mul]
    have hv : 1/C.g - 1/(C.g*P.e) ≤ P.e-1 := by
      field_simp
      have hj := one_le_mul_of_one_le_of_one_le C.gp.le h
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hj)]
    have hu : P.e-1 ≤ (P.e^2-1)/(2*P.T) := by
      field_simp
      linarith only [sq_nonneg (P.e-1),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr P.tt.le)]
    linarith only [hr,hv,hu]
end View
end
end SPR.N9.Roof

