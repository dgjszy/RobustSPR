import SPR.N9.Billing.Probe

/-!
# Uniform loss estimates without a free choice of any weight
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem mx : S.m ≤ S.x := by
  rw [← S.xm,sq]
  exact mul_le_of_le_one_right S.xp.le S.x1.le

theorem small_loss :
    S.r ≤ 2 * S.x * S.root - S.t * S.x * S.root ^ 2 := by
  apply S.lost_middle.trans
  have h₁ := mul_le_mul_of_nonneg_left S.mx (mul_pos S.tp (pow_pos S.root_pos 2)).le
  have h₃ := mul_pos (mul_pos (mul_pos S.tp S.xp) S.root_pos) (sub_pos.mpr S.root_V)
  have h₄ := mul_pos (mul_pos (mul_pos (pow_pos S.tp 2) S.Vp) S.mp) (pow_pos S.root_pos 2)
  linarith only [h₁,h₃,h₄]

theorem r_bound : S.r ≤ 2 * S.x * S.V := by
  linarith only [S.small_loss,mul_pos (mul_pos S.tp S.xp) (pow_pos S.root_pos 2),
    mul_lt_mul_of_pos_left S.root_V (mul_pos (by norm_num : (0 : ℝ) < 2) S.xp)]

theorem T_bound : S.T ≤ S.δ * (2 * S.x + S.B * S.m * S.V) * S.V := by
  have he : S.r ≤ S.z * (2 * S.x + S.B * S.m * S.V) * S.V := by
    have h₁ := mul_le_mul_of_nonneg_left S.mx (mul_pos (sub_pos.mpr S.Bt) (pow_pos S.Vp 2)).le
    have h₂ := mul_pos (mul_pos (sub_pos.mpr S.Bt) (pow_pos S.Vp 2)) S.xp
    have h₃ := mul_pos (mul_pos (sub_pos.mpr (pow_lt_pow_left₀ S.Bt S.Bp.le
      (by decide : (2 : ℕ) ≠ 0))) (pow_pos S.Vp 3)) S.mp
    rw [z]
    linarith only [h₁,h₂,h₃,S.lost_v]
  rw [T,div_le_iff₀ S.zp]
  linarith only [mul_le_mul_of_nonneg_left he S.δp.le]

theorem T_cost : S.T ≤ S.c := by
  rcases S.rn.eq_or_lt with h|h
  · exact (S.Tr.trans h.ge).trans S.cp_pos.le
  have hδ : S.δ < 2 * (1 - S.t) := by
    have he := S.t_lt
    rw [t₀] at he
    rw [δ]
    linarith only [he]
  have h₁ : S.T * (1 - S.t) < S.δ * (S.m * (1 - 2 * S.root + S.t * S.root ^ 2)) := by
    have hl := S.lost_last h
    have hp := pos_of_mul_pos_right
      ((mul_pos h (sub_pos.mpr S.t1)).trans hl) S.vgood.le
    rw [T,div_mul_eq_mul_div,div_lt_iff₀ S.zp]
    linarith only [mul_lt_mul_of_pos_left (hl.trans
      (mul_lt_mul_of_pos_right S.v_z hp)) S.δp]
  have h₂ : S.T < 2 * (S.m * (1 - 2 * S.root + S.t * S.root ^ 2)) := by
    apply lt_of_mul_lt_mul_left _ S.δp.le
    linarith only [h₁,mul_le_mul_of_nonneg_left hδ.le S.Tn]
  have h₃ := mul_le_mul_of_nonneg_left (S.Tr.trans S.small_loss) S.xp.le
  rw [c,le_div_iff₀ (add_pos one_pos (mul_pos (by norm_num) S.xp)),← S.xm]
  rw [← S.xm] at h₂
  linarith only [h₂,h₃]

theorem c_bound : S.c ≤ 2 / 3 := by
  rw [c,div_le_div_iff₀ (add_pos one_pos (mul_pos (by norm_num) S.xp)) (by norm_num)]
  linarith only [S.mx,S.x1]

end Site

end
end SPR.N9.Billing

