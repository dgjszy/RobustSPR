import SPR.N9.FreeRate.Pair

/-!
# Raising the first-root parameter up to the width
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {k n K T : ℝ}

/-- Largest allowed mixed product at the reference separation. -/
def offer (k n K T : ℝ) := K * k * n * (n - k + K) / den k n K T

theorem balance (hk : 0 < k) (hn : 0 < n) (hK : 0 < K) (hT : 0 ≤ T) :
    offer k n K T + (n + K) * space k n K T = K * k := by
  have hd := den_pos hk hn hK hT
  unfold offer space
  field_simp
  unfold den
  ring

theorem square_pay (hk : 0 < k) (hn : k < n) (hK : 0 < K)
    (hT : 0 ≤ T) (hTK : T ≤ K) :
    space k n K T ^ 2 ≤ offer k n K T := by
  have hp := hk.trans hn
  have hd := den_pos hk hp hK hT
  have hh : (k + T)^2 ≤ den k n K T := by
    have he : den k n K T - (k + T)^2 =
        (n - k) * (n + k + T) + (K - T) * (k + T) + K * n := by unfold den; ring
    rw [← sub_nonneg,he]
    have := sub_pos.mpr hn
    have := sub_nonneg.mpr hTK
    positivity
  have h₁ := mul_le_mul hn.le (show K ≤ n - k + K by linarith) hK.le hp.le
  have h₂ := mul_le_mul h₁ hh (sq_nonneg _) (by have := sub_pos.mpr hn; positivity)
  unfold offer space
  rw [div_pow,div_le_div_iff₀ (by positivity) hd]
  convert mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K * k * den k n K T by positivity) using 1 <;> ring

namespace Pair
variable (B : Pair)

/-- The early pair cannot be farther apart than the remaining separation. -/
theorem space_floor (hτ : B.τ ≤ T) (ht : T ≤ B.K) :
    space B.k B.n B.K T ≤ B.r := by
  have hT := B.tp.le.trans hτ
  have hq := square_pay B.kp B.kn B.Kp hT ht
  have h₁ := balance B.kp B.np B.Kp hT
  have h₂ : 4 * B.q ≤ B.r^2 :=
    B.sum.trans (pow_le_pow_left₀ (sub_nonneg.mpr B.early)
      (by linarith only [B.sp,hτ,ht]) _)
  by_contra! hr
  have h₃ := pow_le_pow_left₀ B.rp.le hr.le 2
  have h₄ := mul_lt_mul_of_pos_left hr (add_pos B.np B.Kp)
  have h₅ := mul_le_mul_of_nonneg_right B.rK.le B.sp
  linarith only [h₁,h₂,h₃,h₄,h₅,hq,B.qp,B.second]

end Pair

end SPR.N9.FreeRate
end
