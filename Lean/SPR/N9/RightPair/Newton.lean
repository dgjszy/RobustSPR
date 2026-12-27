import SPR.N9.RightPair.Width

/-!
# The last two Newton terms cost only a single scalar bound
-/
namespace SPR.N9.RightPair
noncomputable section


/-- Ratios of the last two terms in the price interpolation. -/
def last (d h V M c I : ℝ) :=
  (c + (V+h+d*h/(V+I))/(d*(d+I)*h))/(M+I)

section
variable {d h V M c i I : ℝ} (hd : 0 < d) (hh : 0 < h) (hm : 0 < M)
    (hv : M ≤ V) (hc : 0 < c)
include hd hh hm hv hc

theorem last_zero : c < V * last d h V M c 0 := by
  have hV := hm.trans_le hv
  unfold last
  rw [add_zero,add_zero,add_zero,← mul_div_assoc,lt_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left hv hc.le).trans_lt (by
    rw [mul_comm c]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) hV)

theorem last_shift (hi : 0 ≤ I) :
    (V+I)*last d h V M c I ≤ V * last d h V M c 0 := by
  have hV := hm.trans_le hv
  have h₁ : (V+I)/(M+I) ≤ V/M := by
    rw [div_le_div_iff₀ (by positivity) hm]
    linarith only [mul_le_mul_of_nonneg_right hv hi]
  have h₂ : (V+h+d*h/(V+I))/(d*(d+I)*h) ≤ (V+h+d*h/V)/(d*d*h) :=
    div_le_div₀ (by positivity) (add_le_add_right (div_le_div_of_nonneg_left (by positivity)
      hV (le_add_of_nonneg_right hi)) _) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hi) hd.le) hh.le)
  unfold last
  rw [add_zero,add_zero,add_zero,← mul_div_assoc,← mul_div_assoc,
    mul_comm (V+I),mul_comm V (c+_),mul_div_assoc (_+_) (V+I),mul_div_assoc (_+_) V M]
  exact mul_le_mul (add_le_add_right h₂ _) h₁ (by positivity) (by positivity)

end

end
end SPR.N9.RightPair
