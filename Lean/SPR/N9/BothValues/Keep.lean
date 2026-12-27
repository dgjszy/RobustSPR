import SPR.N9.BothValues.TiltTest

/-!
# No loss of inclination in either physical chart
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem enough : span C * drop C C.O < rise C C.π * (P C-right C.O C.v) :=
  (above C).trans (mul_lt_mul_of_pos_right (sub_lt_sub_right
    (lt_left (C.ηξ.trans C.ξπ) (πv C)) _) (sub_pos.mpr (o_lt C)))

theorem big_rise : drop C C.O < rise C C.π := by
  have h : P C-right C.O C.v < span C :=
    (sub_lt_self _ (right_pos (vO C))).trans (lt_add_of_pos_right _ (Zpos C))
  apply lt_of_mul_lt_mul_left _ (span_pos C).le
  exact (enough C).trans (by
    rw [mul_comm (span C)]
    exact mul_lt_mul_of_pos_left h (rise_pos C (πpos C) (πv C)))

theorem top_cost : drop C C.δ * right C.O C.v < rise C C.π * right C.γ C.v := by
  have h₁ : drop C C.δ < span C := add_lt_add_left (across C C.vy (yδ C)) _
  have h₂ : right C.O C.v < drop C C.O := lt_add_of_pos_right _ (Zpos C)
  have h₃ : P C-right C.O C.v < right C.γ C.v :=
    (sub_lt_self _ (right_pos (vO C))).trans (across C C.vγ (C.γn.trans C.ny))
  exact ((mul_lt_mul_of_pos_of_nonneg' h₁ h₂.le (right_pos (vO C)) (span_pos C).le).trans
    (enough C)).trans (mul_lt_mul_of_pos_left h₃ (rise_pos C (πpos C) (πv C)))

theorem keep_lower :
    r C C.Y * r C C.O < tilt C * l C C.π * r C C.γ * r C C.δ := by
  apply lt_of_mul_lt_mul_left _ (lp C (C.ρη.trans C.ηu)).le
  have h : tilt C * full C = l C C.α * r C C.Y * r C C.O :=
    div_mul_cancel₀ _ (full_pos C).ne'
  unfold full at h
  linarith only [h,mul_lt_mul_of_pos_right (earlier C C.αρ (C.ρη.trans C.ηu))
    (mul_pos (rp C (vY C)) (rp C (vO C)))]

theorem tiny :
    fraction C * left C.i C.v * min 1 (tilt C) < right C.O C.v := by
  have h := (div_pos (sub_pos.mpr (across C C.vd (C.dx.trans C.xk)))
    (gap_pos C)).trans (tilted_price C)
  exact sub_pos.mp (pos_of_mul_pos_right h
    (add_pos one_pos (mul_pos (sub_pos.mpr C.uv) (right_pos (vk C)))).le)

theorem keep : 1 ≤ tilt C := by
  have hπ := lp C (πu C)
  have hv := keep_lower C
  unfold l grow at hπ hv
  unfold r fall at hv
  rw [← neg_sub C.v C.u,neg_mul,← sub_eq_add_neg] at hπ
  rw [← neg_sub C.v C.u] at hv
  simp only [neg_mul,← sub_eq_add_neg,sub_neg_eq_add] at hv
  have hg := sub_lt_sub_left (mul_lt_mul_of_pos_left
    (sub_pos.mp (rise_pos C (πpos C) (πv C))) (sub_pos.mpr C.uv)) 1
  exact tilt_test (Zpos C) (right_pos (vO C)) (across C (vδ C) C.δO)
    (right_pos C.vγ) (across C (vY C) C.Yγ) (sub_pos.mpr C.uv)
    ((lt_add_of_pos_right _ (Zpos C)).trans (big_rise C))
    (mul_pos (fraction_pos C) (left_pos (iv C))) hπ hg (top_cost C)
    (debit C) hv (tiny C)

/-- Full payment of the first scale, without a minimum. -/
theorem horizontal :
    (right C.d C.v-right C.k C.v)/gap C <
      (1+(C.v-C.u)*right C.k C.v) * (right C.O C.v-fraction C*left C.i C.v) := by
  simpa only [min_eq_left (keep C),mul_one] using tilted_price C

end
end SPR.N9.BothValues
