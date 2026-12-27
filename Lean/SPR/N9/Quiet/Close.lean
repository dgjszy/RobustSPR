import SPR.N9.Quiet.Limit

/-!
# The small-gain pole case is impossible at or below unit toll
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Quiet
variable (P : Data)

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem low_angular (hm : P.μ ≤ P.Y) (hq : P.M P.q ≤ 1) : P.qA * P.Y < P.qB := by
  have ha := g.peak_angle hm g.z_actual.le (g.quiet_gap hq)
  have hz := P.quiet_order g.Y1
  have hc := P.quietC_order g.Y1
  have hb := add_pos (add_pos_of_nonneg_of_pos g.z_unit P.bp) P.hp
  have hu : 0 < P.quietC P.Y := g.z_actual.trans (g.quiet_gap hq).pos
  have hv := mul_lt_mul hc (add_le_add_left (add_le_add_left hz.le P.b) P.h) hb hu.le
  rw [qA,qB]
  linarith only [mul_lt_mul_of_pos_left hv P.Yp,ha,P.quietC_eq P.Y,P.quiet_eq P.Y]

theorem incompatible {r K : ℝ} (hm : P.μ ≤ P.Y) (hq : P.M P.q ≤ 1)
    (hr : 0 ≤ r) (hk : 0 < K) (hu : K ≤ P.G * (P.limit (P.x ^ 3) + r))
    (ht : P.qB * P.qG r K ≤ P.qA * P.qN r K) (hh : P.affordable (P.x ^ 3) r) : False := by
  have hn : 0 < P.qN r K := mul_pos hk (add_pos_of_pos_of_nonneg g.z_first hr)
  have hl := g.low_price hr hu ((g.quiet_gap hq).price g.z_actual hr hh)
  linarith only [mul_lt_mul_of_pos_right (g.low_angular hm hq) hn,
    mul_lt_mul_of_pos_left hl g.qBp,mul_le_mul_of_nonneg_right ht P.Yp.le]

/-- Equation (1673) includes equality at M(q) = 1. -/
theorem quiet (hq : P.M P.q ≤ 1) : P.Y < P.μ := by
  by_contra! hm
  rcases g.ends P.crude (P.ra.trans P.ab).le with he|he
  · refine g.incompatible hm hq le_rfl
      (mul_pos P.Gp (div_pos (add_pos (mul_pos (by norm_num) P.qp)
        (mul_pos (by norm_num) P.pp)) (by norm_num))) ?_ g.det_zero he
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left P.reach_three P.Gp.le
  exact g.incompatible hm hq P.bp.le (mul_pos P.Gp (add_pos P.qp P.bp))
    (mul_le_mul_of_nonneg_left (add_le_add_left P.reach_q _) P.Gp.le) g.det_right he
end Ridge

theorem Tests.quiet {P : Data} (g : P.Tests) (hq : P.M P.q ≤ 1) : P.Y < P.μ :=
  g.ridge.quiet hq

end
end SPR.N9.Plane.Data
