import SPR.N9.Fold.Height

/-!
# A strict height bound and a closed two-point alternative
-/
namespace SPR.N9.Plane.Data
noncomputable section

variable (P : Data)

def anglePolynomial (s H : ℝ) :=
  (2 * s - 1 - P.Y * (P.b + H - P.b * H)) * (P.rC + H) * (P.rZ + P.b) -
    (1 - P.b) * (1 - 2 * s * H + P.Y * H ^ 2) * (P.rC - P.rZ)

namespace Up
variable {P} (u : P.Up)
include u

theorem first_height : 2 * P.h - 1 < P.b * P.h * P.Y := by
  have he := u.positive
  rw [excess,sub_pos,lt_div_iff₀ (add_pos P.qp P.hp),qi] at he
  apply lt_of_mul_lt_mul_left _ (add_pos one_pos P.qp).le
  linarith only [he,sq_nonneg (1 - P.h)]

theorem height : P.h < 7 / 10 := by
  have ht := u.g.arch_bound
  have he : 0 < 3 - 2 * P.h := by linarith only [P.h1]
  have hu := pow_lt_one₀ (mul_pos (mul_pos P.sp P.radp) he).le ht (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,P.rad_sq,P.ss] at hu
  have hb : (2 * P.h - 1) * (3 - 2 * P.h) ^ 2 < 1 := by
    linarith only [hu,mul_lt_mul_of_pos_right u.first_height (pow_pos he 2)]
  by_contra! h
  have hs : 0 < 3 * (2 * P.h - 1) - (2 * P.h - 1) ^ 2 - 1 := by
    linarith only [h,mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr P.h1).le]
  linarith only [hb,mul_pos hs (sub_pos.mpr P.h1)]

theorem angle_negative : P.anglePolynomial P.s P.h < 0 := by
  have he := u.g.outer_angle u.rz0 u.gap
  have hi := sub_pos.mpr P.b1
  have hs := single P.hp P.h1 u.g.s1.le
  rw [angleAt,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hs 2)] at he
  field_simp at he
  rw [anglePolynomial,← P.ss]
  rw [← P.ss] at he
  linarith only [he]

/-- The cleared angular difference is a concave quadratic in H. -/
theorem angle_ends :
    P.anglePolynomial P.s P.boundH < 0 ∨ P.anglePolynomial P.s P.upperH < 0 := by
  by_contra! h
  have hl := sub_pos.mpr u.g.base_lt
  have hr := sub_pos.mpr u.upperH_gt
  have hh := sub_pos.mpr (u.g.base_lt.trans u.upperH_gt)
  have ha := mul_nonneg hr.le h.1
  have hb := mul_nonneg hl.le h.2
  have ht := mul_neg_of_pos_of_neg hh u.angle_negative
  have hm := mul_pos (mul_pos (mul_pos P.Yp (sub_pos.mpr P.b1)) (add_pos u.rc0 P.bp))
    (mul_pos (mul_pos hl hr) hh)
  unfold anglePolynomial at ha hb ht
  linarith only [ha,hb,ht,hm]
end Up
end
end SPR.N9.Plane.Data
