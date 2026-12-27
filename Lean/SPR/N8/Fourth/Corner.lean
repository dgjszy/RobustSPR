import SPR.N8.Fourth.Slopes

/-!
# The near-singular corner of the fourth-cell box

The first derivative forces r close to one. The strict charge then
controls s linearly in 1-V, rather than only by its square root.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

variable (hv : 999 / 1000 ≤ F.V)

include hv

theorem near :
    1 - 4 * F.t < F.r := by
  have hs : debt F.z ≤ 2*debt F.U := by
    rw [debt_of F.dp F.zd F.zt,debt,← mul_div_assoc,
      div_le_div_iff₀ (sub_pos.mpr F.ud) (sub_pos.mpr F.ut)]
    have h : 1-F.U ≤ 2*(F.D-F.U) := by linarith only [hv,F.vd,F.tri,F.bp]
    linarith only [mul_le_mul_of_nonneg_left h F.up.le]
  have ht : 2*F.t/(F.k+F.t) ≤ 2*F.t := by
    rw [div_le_iff₀ (add_pos F.kp F.tp)]
    have h : 1 ≤ F.k+F.t := by linarith only [F.ko,F.tp]
    simpa using mul_le_mul_of_nonneg_left h (mul_pos (by norm_num : (0:ℝ)<2) F.tp).le
  have he : 1-2*F.t < 2*plus F.r := by linarith only [hs,ht,F.H]
  rw [plus,← mul_div_assoc,lt_div_iff₀ (add_pos one_pos F.rp)] at he
  rcases le_or_gt F.r 1 with hr|hr
  · linarith only [he,mul_le_mul_of_nonneg_left hr F.tp.le]
  · linarith only [hr,F.tp]

theorem narrow : F.s < 3 * (1 - F.V) := by
  have he := mul_lt_mul_of_pos_right (F.near hv) F.vp
  rw [sub_mul,one_mul,mul_assoc,F.tv] at he
  have h₁ : 9/10 < F.r*F.V := by linarith only [he,hv,F.tri,F.up]
  have h₂ := mul_lt_mul_of_pos_left h₁ F.sp
  have hh := F.tight
  unfold a k at hh
  have h₃ := mul_nonneg (sq_nonneg F.s) (mul_pos F.rp F.vp).le
  linarith only [h₂,h₃,hh,he,F.tri,F.up,F.vt]

theorem near_sq : F.s ^ 2 < 9 / 1000 * (1 - F.V) := by
  have ht := pow_lt_pow_left₀ (F.narrow hv) F.sp.le (by decide : 2 ≠ 0)
  linarith only [ht,mul_nonneg (sub_nonneg.mpr F.vt.le) (sub_nonneg.mpr hv)]

theorem short : F.R < 1 / 4 := by
  have h₁ : 9/10 < F.D-F.U := by linarith only [hv,F.vd,F.tri,F.bp]
  have h₂ : 9/10*(1-F.V) < F.D-F.V := by linarith only [F.ss,F.near_sq hv,F.vt]
  have h₃ := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr F.vd)
  have h₄ : (F.D+F.B)^2 < 2^2 :=
    pow_lt_pow_left₀ (by linarith only [F.dt,F.tri,F.up,F.vp]) (add_pos F.dp F.bp).le
      (by decide)
  rw [R,div_lt_div_iff₀ (mul_pos (sub_pos.mpr F.ud) (sub_pos.mpr F.vd)) (by norm_num)]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄.le (sq_nonneg F.s),F.near_sq hv,F.vt]

end Window

end
end SPR.N8.Fourth
