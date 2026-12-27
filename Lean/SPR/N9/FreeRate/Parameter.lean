import SPR.N9.FreeRate.High
import SPR.N9.FreeRate.Physical

/-!
# One first-root budget for both effective tests
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {k n K T U t : ℝ}

theorem space_mono (hk : 0 < k) (hn : k < n) (hK : 0 < K)
    (hT : 0 ≤ T) (hU : T ≤ U) :
    space k n K T ≤ space k n K U := by
  have hp := hk.trans hn
  rw [space,space,div_le_div_iff₀ (den_pos hk hp hK hT) (den_pos hk hp hK (hT.trans hU)),
    ← sub_nonneg]
  have h : 0 ≤ K * k * n * (n - k + K) * (U - T) := by
    have := sub_pos.mpr hn
    have := sub_nonneg.mpr hU
    positivity
  convert h using 1
  unfold den
  ring

theorem bid_mono (hk : 0 < k) (hn : k < n) (hK : 0 < K)
    (hT : 0 ≤ T) (hU : T ≤ U) (ht : 0 < t) :
    bid k n K T t ≤ bid k n K U t := by
  have h := hk.trans hn
  have ha := sub_pos.mpr hn
  have hu := hT.trans hU
  have hs := space_mono hk hn hK hT hU
  have hd := den_pos hk h hK hT
  have he := den_pos hk h hK hu
  have hf : den k n K T ≤ den k n K U := by unfold den; gcongr
  apply div_le_div₀ (add_pos h (space_pos hk h hK hu)).le (add_le_add le_rfl hs)
    (add_pos one_pos (debit_pos hk hn hK hu ht))
  rw [debit_form hk hn hK hT ht,debit_form hk hn hK hu ht]
  gcongr

namespace Pair
variable (B : Pair) {m : ℝ}

/-- Separate monotonicity in T permits nonuniform choices across layouts. -/
theorem at_budget (hk : 1 < B.k) (hm : 0 < m) (hA : B.k - B.K < 1 - m)
    (hT : 0 ≤ T) (ht : T ≤ max B.τ m) :
    space 1 B.n m T < B.r ∧
    m * bid 1 B.n m T 1 < (B.n - 1) * (B.k - 1) + (1 - (B.k - B.K)) * B.rate 1 ∧
    bid 1 B.n m T B.n * ((B.n - 1 + m) / (B.n - 1)) <
      B.rate B.n * ((B.n - B.k + B.K) / (B.n - B.k)) := by
  have h₀ := hk.trans B.kn
  have h₁ := sub_pos.mpr h₀
  have h₂ : max B.τ m = B.τ ∨ B.τ ≤ max B.τ m ∧ max B.τ m ≤ B.K := by
    rcases le_total m B.τ with h | h
    · exact Or.inl (max_eq_left h)
    rw [max_eq_right h]
    exact Or.inr ⟨h,by linarith only [hk,hA]⟩
  obtain ⟨hr,hx,hn⟩ := B.triple hk hm hA h₂
  exact ⟨(space_mono one_pos h₀ hm hT ht).trans_lt hr,
    (mul_le_mul_of_nonneg_left (bid_mono one_pos h₀ hm hT ht one_pos) hm.le).trans_lt hx,
    (mul_le_mul_of_nonneg_right (bid_mono one_pos h₀ hm hT ht B.np) (by positivity)).trans_lt hn⟩
end Pair

end SPR.N9.FreeRate
end
