import SPR.N9.FreeRate.Cost
import SPR.N9.FreeRate.Unit

/-!
# A simultaneous bound on room and both effective amplitudes
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {m k n K T : ℝ}

theorem space_lower (hm : 0 < m) (hk : 1 < k) (hn : k < n) (hK : m < K)
    (ht : 0 ≤ T) :
    space 1 n m T < space k n K T := by
  have hp := one_pos.trans hk
  have ha := hp.trans hn
  exact (space_root one_pos ha hm ht hk).trans (space_width hp ha hm ht hK)

theorem high_lower (hm : 0 < m) (hu : m < 1) (hk : 1 < k) (hn : k < n) (hK : m < K)
    (ht : 0 ≤ T) :
    bid 1 n m T n * ((n - 1 + m) / (n - 1)) < bid k n K T n * ((n - k + K) / (n - k)) := by
  have hp := one_pos.trans hk
  have ha := hp.trans hn
  have h₀ := hk.trans hn
  rw [bid_n one_pos h₀ hm ht,bid_n hp hn (hm.trans hK) ht]
  have hcost := (cost_width hp hn hm ht hK).trans (cost_root hu hk hn hm ht)
  have hspace := space_lower hm hk hn hK ht
  exact (div_lt_div_of_pos_right (add_lt_add_right hspace _)
    (cost_pos one_pos h₀ hm ht)).trans_le
    (div_le_div_of_nonneg_left (add_pos ha (space_pos hp ha (hm.trans hK) ht)).le
      (cost_pos hp hn (hm.trans hK) ht) hcost.le)

namespace Pair
variable (B : Pair)

theorem rate_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : B.rate a ≤ B.rate b := by
  have h := B.tp
  have hs := B.sp
  have hq := B.qp
  have hr := sub_pos.mpr B.rK
  have hb := ha.trans_le hab
  unfold rate charge
  apply div_le_div_of_nonneg_left ((add_pos B.np B.rp).le.trans B.bottom) (by positivity)
  apply add_le_add le_rfl
  exact div_le_div₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_left hq.le (by positivity)
      (add_le_add hab le_rfl))) (by positivity) (add_le_add hab le_rfl)

/-- A common choice of the first - root parameter gives the three strict estimates. -/
theorem triple (hk : 1 < B.k) (hm : 0 < m) (hA : B.k - B.K < 1 - m)
    (hT : T = B.τ ∨ B.τ ≤ T ∧ T ≤ B.K) :
    space 1 B.n m T < B.r ∧
    m * bid 1 B.n m T 1 < (B.n - 1) * (B.k - 1) + (1 - (B.k - B.K)) * B.rate 1 ∧
    bid 1 B.n m T B.n * ((B.n - 1 + m) / (B.n - 1)) <
      B.rate B.n * ((B.n - B.k + B.K) / (B.n - B.k)) := by
  have h₁ : m < 1 - (B.k - B.K) := by linarith only [hA]
  have h₂ : 1 - (B.k - B.K) < 1 := by linarith only [B.Kk]
  have h₃ : m < B.K := by linarith only [hA,hk]
  have ht : 0 ≤ T := by
    rcases hT with rfl | h
    · exact B.tp.le
    exact B.tp.le.trans h.1
  have hr : space B.k B.n B.K T ≤ B.r := by
    rcases hT with rfl | h
    · exact B.space_actual
    exact B.space_floor h.1 h.2
  have hc := unit_lower hk B.kn hm h₁ h₂ ht
  rw [show B.k - 1 + (1 - (B.k - B.K)) = B.K by ring] at hc
  have hp := sub_pos.mpr B.kn
  have hg := B.Kp
  exact ⟨(space_lower hm hk B.kn h₃ ht).trans_le hr,
    hc.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (B.bid_lower hT one_pos) (hm.trans h₁).le)),
    (high_lower hm (h₁.trans h₂) hk B.kn h₃ ht).trans_le
      (mul_le_mul_of_nonneg_right (B.bid_lower hT B.np) (by positivity))⟩
end Pair

end SPR.N9.FreeRate
end
