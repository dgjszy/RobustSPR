import SPR.N9.Quiet.Determinant

/-!
# Elementary lower bounds for the cubic reach
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Quiet
variable (P : Data)

theorem reach_three : (3 * P.q + 2 * P.p) / 4 ≤ P.limit (P.x ^ 3) := by
  have ht : 0 ≤ 1 - P.x ^ 2 := (sub_pos.mpr (pow_lt_one₀ P.xp.le P.x1 (by decide))).le
  have hk : 0 ≤ (1 - P.x) * (1 - P.x ^ 2) + P.x ^ 3 :=
    add_nonneg (mul_nonneg (sub_pos.mpr P.x1).le ht) (pow_pos P.xp 3).le
  apply le_of_mul_le_mul_right _ (mul_pos P.xp P.Hp)
  have he := P.price_x 0
  rw [S,H,add_zero] at he
  rw [H]
  linarith only [he,mul_nonneg P.pp.le hk,
    congrArg (fun z => z * (1 + P.x + P.x ^ 2)) P.xq]

theorem reach_q : P.q ≤ P.limit (P.x ^ 3) :=
  P.qlower (pow_pos P.xp 3).le (sub_pos.mp P.reach_x)

theorem z_lt_p : P.quietZ 0 < P.p := by
  have he : 0 < P.toll 0 := by
    rw [toll,mul_zero,add_zero]
    exact div_pos (mul_pos P.qip P.qp) P.qdp
  exact sub_lt_self _ (div_pos (mul_pos (mul_pos P.pp (add_pos P.pp P.bp)) he) P.denomQp)

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem z_actual : 0 < P.quietZ P.Y := g.z_unit.trans_lt (P.quiet_order g.Y1)
theorem z_first : 0 < P.quietZ 0 := g.z_actual.trans (P.quiet_order P.Yp)

theorem c_first : P.p < P.quietC 0 :=
  lt_add_of_pos_right _ (mul_pos (P.linep P.bp) (add_pos g.z_first P.bp))

theorem qBp : 0 < P.qB := sub_pos.mpr (P.z_lt_p.trans g.c_first)

theorem low_price {K r : ℝ} (hr : 0 ≤ r)
    (hu : K ≤ P.G * (P.limit (P.x ^ 3) + r))
    (ht : P.cheap (P.x ^ 3) r (P.quietZ P.Y) (P.quietC P.Y)) :
    P.qN r K < P.Y * P.qG r K := by
  have hh := mul_le_mul_of_nonneg_right hu (add_pos_of_pos_of_nonneg g.z_actual hr).le
  have hc := mul_lt_mul_of_pos_left (P.quietC_order P.Yp)
    (mul_pos P.Yp (add_pos_of_pos_of_nonneg P.pp hr))
  unfold cheap at ht
  rw [qN,qG]
  linarith only [hh,ht,hc,congrArg (fun u => K * u) (P.quiet_eq P.Y)]
end Ridge
end
end SPR.N9.Plane.Data
