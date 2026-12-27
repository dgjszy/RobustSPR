import Mathlib.Tactic

/-!
# Lowering the slope only in the branch with no loss
-/

namespace SPR.N9.Quartet

noncomputable section


theorem product_bound {m p k R : ℝ} (hm : 0 < m) (he : p = m + 1)
    (hk : k ≤ 2) (hc : 0 < 1 + k / m) (hr : 0 < R) (hr' : R < m / p) :
    (1 + k / m) * R ^ 2 < 1 := by
  have hp : 0 < p := by linarith only [hm,he]
  apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr' hr.le (by decide : 2 ≠ 0)) hc).trans
  field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hk hm.le]

theorem lower_cost {B N t a : ℝ} (hb : B < 1) (ha : 0 < a) (ht : a ≤ t)
    (hn : 0 ≤ N + t) :
    (1 + a) * (N + a) - B * (a / (1 + a)) ≤ (1 + t) * (N + t) - B * (t / (1 + t)) := by
  have hp := ha.trans_le ht
  have hu : B * (t / (1 + t) - a / (1 + a)) ≤ t - a := by
    rw [show t / (1 + t) - a / (1 + a) = (t - a) / ((1 + t) * (1 + a)) by field_simp; ring,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hg : B < (1 + t) * (1 + a) := by linarith only [hb,ha,hp,mul_pos ha hp]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr ht)
  linarith only [hu,mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hn ha.le)]

end
end SPR.N9.Quartet

