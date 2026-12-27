import SPR.N9.Roof.Weight
import SPR.N9.Roof.Contact

/-!
# A common positive-width charge at every internal point
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p


theorem identity {y z : ℝ} (h : y + F.s * z ≠ 0) :
    (y + F.s * P.G * z) * F.square y z =
      (y + F.s * P.T * z) * C.value y z + y * z * P.weight F y z := by
  apply mul_left_cancel₀ P.pos_d.ne'
  rw [mul_add,← p.q_form h,← p.s_form h]
  exact P.gap_form F h

theorem charge {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 < y + F.s * z) :
    P.weight F y z ≤
      P.weight F 1 0 * (y + F.h * z) * (y + F.s * P.Z * z) *
        (y + F.s * F.O * z) * (y + F.s * z) ^ 4 := by
  have hs := F.sp
  have hc := P.cp
  have hd := P.dp
  have hx : 0 < node P.c P.d F.s y z := by
    refine div_pos ?_ he
    rcases hy.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      rw [mul_assoc P.c]
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hc he)
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hu : node P.c P.d F.s y z ≤ P.d := by
    rw [node,div_le_iff₀ he]
    linarith only [mul_nonneg (sub_nonneg.mpr P.cd.le) (mul_nonneg hs.le hz)]
  have hh : F.s*chi P.c P.d P.j ≤ F.h := by
    rw [← p.y]
    exact mul_le_mul_of_nonneg_left (chi_late P.cd P.dy P.yj).le hs.le
  have h₁ := zero_lt_one.trans (chi_one P.cd P.dj)
  have h₂ := P.rate_pos F
  have h₃ := P.dpay _ hx
  have h₄ := P.dpay _ hd
  have h₅ := P.dmono hx hu
  have h₆ := zero_lt_one.trans P.zp
  have h₇ := F.OP
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left h₅ h₂.le)
    (add_le_add_right (mul_le_mul_of_nonneg_right hh hz) y)
    (by positivity) (by positivity)
  rw [P.at_high,Model.weight]
  rw [p.O]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)) (by positivity)

end View
end
end SPR.N9.Roof

