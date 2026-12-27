import SPR.N8.Horizontal.Weight

/-!
# The ordinary odd width is bounded by its reading at d
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Infinity Projection

namespace Mapped

variable {S Q : ℝ[X]} {P : Data S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem weight_bound {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 < y + F.s * z) :
    P.weight F y z ≤ P.weight F 1 0 * (y + F.h * z) * (y + F.s * z) ^ 5 := by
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
  have h₃ := P.dw.pos _ hx
  have h₄ := P.dw.pos _ hd
  have h₅ := P.dw.mono hx.le hu
  have hb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu h₂.le) h₅ h₃.le
    (mul_pos h₂ hd).le) (add_le_add_right (mul_le_mul_of_nonneg_right hh hz) y)
    (by positivity) (by positivity)
  have ht : P.weight F 1 0 = P.rate F*P.d*P.D.eval P.d := by simp [Data.weight,node]
  rw [ht]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg he.le _)

end Mapped

end
end SPR.N8.Horizontal
