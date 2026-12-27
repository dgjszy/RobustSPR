import SPR.N9.Billing.Cap

/-!
# The square-root probe and the two competing estimates
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem negative_at :
    S.p * (1 - S.m) ≤ S.n + 2 * S.x * S.root + S.m * (S.K + S.H) := by
  have hx := mul_pos S.xp S.root_pos
  have hd := add_pos S.np hx
  have hh : S.m * (S.K * S.H / (S.n + S.x * S.root)) < S.x * S.root := by
    rw [← mul_div_assoc,div_lt_iff₀ hd,← S.xm,← S.square]
    linarith only [mul_pos S.np hx]
  linarith only [S.negative (le_add_of_nonneg_right hx.le),hh]

theorem lost_middle : S.r ≤ (1 - S.t * S.V) * (2 * S.x * S.root + S.t * S.m * S.root ^ 2) := by
  rcases S.rn.eq_or_lt with h|h
  · rw [← h]
    have h₁ := S.xp
    have h₂ := S.root_pos
    have h₃ := S.mp
    have h₄ := S.tp
    exact mul_nonneg S.vgood.le (by positivity)
  have he := S.under h S.gain₁
  rw [S.square]
  apply le_trans he.le
  apply mul_le_mul_of_nonneg_left _ S.vgood.le
  linarith only [S.negative_at]

theorem lost_v : S.r ≤ (1 - S.t * S.V) * (2 * S.x * S.V + S.t * S.m * S.V ^ 2) := by
  apply S.lost_middle.trans
  apply mul_le_mul_of_nonneg_left _ S.vgood.le
  exact add_le_add (mul_le_mul_of_nonneg_left S.root_V.le (mul_pos (by norm_num) S.xp).le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.root_pos.le S.root_V.le _)
      (mul_pos S.tp S.mp).le)

theorem lost_last (hr : 0 < S.r) :
    S.r * (1 - S.t) < (1 - S.t * S.V) * (S.m * (1 - 2 * S.root + S.t * S.root ^ 2)) := by
  have he := S.under hr S.gain₂
  have h₀ := mul_pos S.vgood S.np
  have hp : S.r < (1 - S.t * S.V) * (S.m * (1 - S.K - S.H + S.t * S.K * S.H) / (1 - S.t)) := by
    linarith only [h₀,he]
  rw [← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr S.t1)] at hp
  apply hp.trans_le
  rw [S.square]
  apply mul_le_mul_of_nonneg_left _ S.vgood.le
  apply mul_le_mul_of_nonneg_left _ S.mp.le
  linarith only [S.twice_root]

theorem last_simple (hr : 0 < S.r) : S.r * S.δ < S.z * (2 * S.m) := by
  have hδ : S.δ < 2 * (1 - S.t) := by
    have he := S.t_lt
    rw [t₀] at he
    rw [δ]
    linarith only [he]
  have hx := good S.tp.le S.t1 (S.root_V.trans S.V1).le
  have h₁ := S.lost_last hr
  have h₂ : S.r * (1 - S.t) < S.z * S.m := by
    linarith only [h₁,mul_lt_mul_of_pos_right S.v_z S.mp,
      mul_pos (mul_pos (mul_pos S.vgood S.mp) S.root_pos) (add_pos one_pos hx)]
  linarith only [h₂,mul_lt_mul_of_pos_left hδ hr]

end Site

end
end SPR.N9.Billing

