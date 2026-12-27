import SPR.N9.Jump.Estimate

/-!
# Both physical inequalities use the same pair of substituted positions
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

theorem bump_pos (hp : 3 / 2 ≤ P.p) {e : ℝ} (he : 0 ≤ e) : 0 < P.bump e := by
  have hb := P.bp
  have hh := P.pp
  exact mul_pos (by linarith only [hp]) (by positivity)

theorem ell_one : P.ell ≤ 1 := by linarith only [P.ell_lt,P.hp]

theorem base_positive : 0 < P.gainBase := by
  have h := P.pp
  have hb := P.bp
  unfold gainBase
  positivity

namespace Tests
variable {P} (g : P.Tests)
include g

theorem paid {n : ℕ} (ht : Jump.check false n = true) (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p)
    (ha : P.affordable (P.x ^ 3) (n * P.b / 2)) :
    P.gainNeed P.ell < P.Y * P.gainBase := by
  have hs := P.estimate ht h hp
  rw [P.price_id] at hs
  have hv := nonneg_of_mul_nonneg_left hs (mul_pos (mul_pos P.jFp P.jIp) P.jDp)
  have hr : 0 ≤ n * P.b / 2 := div_nonneg (mul_nonneg (Nat.cast_nonneg n) P.bp.le) (by norm_num)
  have hx := g.big_gap.price (P.z₁_pos hp) hr ha
  have hc := P.pp.trans (P.c₁_gt hp)
  apply lt_of_mul_lt_mul_left _ (mul_pos (add_pos_of_pos_of_nonneg hc hr)
    (add_pos_of_pos_of_nonneg P.pp hr)).le
  linarith only [hv,mul_lt_mul_of_pos_right hx P.base_positive]

theorem paid_gain (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p) :
    P.gainNeed P.ell < P.Y * P.gainBase := by
  have hb : P.r ≤ P.b / 2 := (P.ra.trans g.small).le.trans
    (by linarith only [mul_le_mul_of_nonneg_left h P.bp.le])
  rcases g.ends P.crude hb with hh|hh
  · apply g.paid Jump.left h hp
    simpa using! hh
  apply g.paid Jump.right h hp
  simpa using! hh

theorem paid_angle (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p) :
    P.angular 1 * (P.p + P.t) * P.barrier P.ell < P.bump P.ell := by
  have hs := P.estimate Jump.angular h hp
  rw [Nat.cast_zero,zero_mul,zero_div,P.slope_id] at hs
  have ha := nonneg_of_mul_nonneg_left hs (pow_pos P.jFp 2)
  have hh := g.tilted P.at_one g.big_gap (P.z₁_pos hp).le
  have hb := P.barrier_pos hp P.ell_one
  have hc := P.pp.trans (P.c₁_gt hp)
  have he := mul_pos (add_pos P.pp P.tp) hb
  have hm := mul_nonneg (sub_pos.mpr (P.c₁_gt hp)).le
    (show 0 ≤ 1 - 2 * P.t by linarith only [h,P.th])
  have hr := mul_pos hb (sub_pos.mpr g.big_gap.pos)
  have hi := add_pos (mul_pos (by norm_num : (0:ℝ) < 2) hc) one_pos
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (add_pos hc P.tp)
    (add_pos (P.z₁_pos hp) P.bp)) hi).le
  linarith only [mul_lt_mul_of_pos_right hh (mul_pos he hi),
    mul_nonneg hm hr.le, mul_nonneg ha (add_pos hc P.tp).le]
end Tests
end
end SPR.N9.Plane.Data
