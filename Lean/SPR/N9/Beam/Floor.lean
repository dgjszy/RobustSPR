import SPR.N9.Beam.DriftCost
import SPR.N9.Beam.EarlyCost

/-!
# Both lower bounds on the square_floor of the true second odd root
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem one_uplift : 1 < P.uplift :=
  lt_add_of_pos_right _ (div_pos (mul_pos P.Op P.qp) (add_pos P.lp P.ωp))

theorem base_R : 1 < P.ω * P.R := by
  rw [P.ωR]
  exact lt_add_of_pos_right _ (div_pos (mul_pos P.αp (sub_pos.mpr P.OK)) P.Op)

theorem R_cost : P.ω * P.R * P.O = P.O + P.α * (P.K - P.O) := by
  rw [P.ωR,add_mul,one_mul,div_mul_cancel₀ _ P.Op.ne']

theorem square_R : (1 + P.α) ^ 2 < P.R := by
  apply lt_of_mul_lt_mul_left _ P.ωp.le
  apply lt_of_mul_lt_mul_right _ P.Op.le
  rw [P.R_cost]
  have he : P.O + P.α * (P.H - P.O) = P.O + P.α * (P.ω * P.α) := by rw [P.ωα]
  refine lt_of_le_of_lt ?_ (show P.O + P.α * (P.H - P.O) < _ from
    by linarith only [mul_lt_mul_of_pos_left P.HK P.αp])
  rw [he]
  unfold ω
  linarith only [sq_nonneg (P.O - (1 - P.O) * P.α)]

theorem square_floor {b : ℝ} (hb : 0 ≤ b) (h : b < P.α) : (1 + b) ^ 2 < P.R :=
  (pow_lt_pow_left₀ (show 1 + b < 1 + P.α by linarith only [h])
    (by linarith only [hb]) (by decide : 2 ≠ 0)).trans
    P.square_R

theorem alpha_above {b : ℝ} (hp : b * (1 + P.r P.L.h) < P.r P.L.h) : b < P.α := by
  apply lt_of_mul_lt_mul_right _ (add_pos one_pos P.hpos).le
  linarith only [hp,P.rα]

theorem min_R : 4 / 3 < P.R := by
  by_cases he : P.ω ≤ 3 / 4
  · linarith only [P.base_R,mul_le_mul_of_nonneg_right he P.Rp.le]
  have h : 3 / 19 < P.α := by
    apply P.alpha_above
    linarith only [he,P.fourth_rate]
  linarith only [P.square_floor (by norm_num) h]

theorem mid_R (h : 7 / 10 ≤ P.lam) : 9 / 5 < P.R := by
  have hs : 0 < P.k P.L.s - 1 := sub_pos.mpr (P.bk.trans (P.ck.trans P.sk))
  have h₁ := mul_le_mul_of_nonneg_left h hs.le
  rw [P.klam] at h₁
  have h₂ : 11 / 32 < P.α := by
    apply P.alpha_above
    linarith only [h₁,P.first_rate,P.ω1]
  linarith only [P.square_floor (by norm_num) h₂]

theorem long_alpha (h : 97 / 100 ≤ P.lam) : 79 / 200 < P.α := by
  have hs : 0 < P.k P.L.s - 1 := sub_pos.mpr (P.bk.trans (P.ck.trans P.sk))
  have h₁ := mul_le_mul_of_nonneg_left h hs.le
  rw [P.klam] at h₁
  apply P.alpha_above
  linarith only [h₁,P.first_rate,P.ω1]

theorem long_lower (h : 97 / 100 ≤ P.lam) : 9 / 13 < P.t := by
  have hp := div_pos (mul_pos (pow_pos P.tp 2) P.qp) (pow_pos P.lp 2)
  have hr := P.square_floor (by norm_num) (P.long_alpha h)
  have ht := mul_lt_mul_of_pos_left
    (hr.trans (lt_mul_of_one_lt_left P.Rp P.one_uplift)) P.Zp
  by_contra! ht'
  have hu := mul_self_le_mul_self P.tp.le ht'
  linarith only [P.demand,P.t₂,ht,hp,hu]

end View

end
end SPR.N9.Beam

