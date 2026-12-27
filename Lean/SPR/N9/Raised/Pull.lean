import SPR.N9.Raised.Read

/-!
# Preserve strict signs when the lower distance is zero
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Raised
variable (P : Data)

theorem cDp : 0 < P.cD := add_pos
  (add_pos (pow_pos P.pp 2) (mul_pos P.pp P.qp)) (pow_pos P.qp 2)

theorem cD_eq : P.cD * P.limit (P.x ^ 3) = P.cD * P.q + P.p ^ 3 := by
  rw [limit,mul_add,← mul_div_assoc,add_comm,← eq_sub_iff_add_eq,
    div_eq_iff P.reach_x.ne',x,cD]
  have he := P.qp
  field_simp
  ring

namespace Up
variable {P} (u : P.Up)
include u

theorem rz0 : 0 ≤ P.rZ := by
  have he := u.window.positive
  rw [P.readZ,u.rZ_eq] at he
  exact nonneg_of_mul_nonneg_left he (mul_pos (mul_pos (by norm_num) u.rFp) P.widp)
theorem rc0 : 0 < P.rC := u.rz0.trans_lt u.gap.pos

theorem lower_price {r w : ℝ} (hr : 0 ≤ r) (ht : P.affordable w r) :
    P.cheap w r P.rZ P.rC := by
  rcases (add_nonneg u.rz0 hr).eq_or_lt with he|he
  · rw [cheap,← he,mul_zero,zero_mul]
    exact mul_pos (mul_pos P.Yp (add_pos_of_pos_of_nonneg u.rc0 hr))
      (add_pos_of_pos_of_nonneg P.pp hr)
  have h₁ := mul_lt_mul_of_pos_right ht he
  have h₂ := mul_le_mul_of_nonneg_left (u.gap.cross he.le)
    (mul_pos P.Yp (add_pos_of_pos_of_nonneg P.pp hr)).le
  apply lt_of_mul_lt_mul_right _ (add_pos_of_pos_of_nonneg P.zp hr).le
  linarith only [h₁,h₂]

theorem psi_neg (h : P.μ ≤ P.Y) : P.psi < 0 := by
  have he := u.g.peak_angle h u.rz0 u.gap
  have hm := mul_pos (mul_pos P.Yp (add_pos u.rc0 P.bp)) (sub_pos.mpr u.g.base_lt)
  have ht : P.Y * (P.rC * (P.rZ + P.b + P.boundH) + P.b * P.boundH) < P.rC - P.rZ :=
    by linarith only [he,hm]
  rw [psi,P.wR_eq,u.rC_eq,u.rZ_eq]
  linarith only [mul_lt_mul_of_pos_right ht
    (mul_pos (mul_pos P.qip (pow_pos u.rFp 2)) P.widp)]

theorem theta_neg {r D B : ℝ} (hr : 0 ≤ r) (hd : 0 < D)
    (hb : B ≤ D * (P.limit (P.x ^ 3) + r)) (ha : P.affordable (P.x ^ 3) r) :
    P.thetaR r D B < 0 := by
  have he := u.lower_price hr ha
  have hi := mul_le_mul_of_nonneg_right hb (mul_nonneg P.Gp.le (add_nonneg u.rz0 hr))
  have ht : B * (P.G * (P.rZ + r)) < D * (P.Y * (P.rC + r) * (P.p + r)) :=
    by linarith only [hi,mul_lt_mul_of_pos_left he hd]
  rw [thetaR,P.wR_eq,P.qj_eq,u.rC_eq,u.rZ_eq]
  linarith only [mul_lt_mul_of_pos_right ht
    (mul_pos (mul_pos (pow_pos P.qip 2) u.rFp) P.widp)]
end Up
end
end SPR.N9.Plane.Data
