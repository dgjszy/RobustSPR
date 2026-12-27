import SPR.N9.Billing.Derivative

/-!
# Reading the same high weights at s and to the left of r
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem analytic_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : 0 < S.high x :=
  Finset.sum_pos (fun i _ ↦ div_pos (S.weight_pos i) (mul_pos
    (good hx hx' ((S.σV i).trans S.V1).le) (good hx hx' ((S.τV i).trans S.V1).le)))
      Finset.univ_nonempty

theorem analytic_bound :
    (1 - S.t * S.K) * (1 - S.t * S.H) * S.high S.t ≤ 1 - S.m := by
  rw [high,Finset.mul_sum,← S.unit]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := good S.tp.le S.t1 ((S.σV i).trans S.V1).le
  have h₂ := good S.tp.le S.t1 ((S.τV i).trans S.V1).le
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos h₁ h₂),mul_comm _ (S.weight i)]
  apply mul_le_mul_of_nonneg_left _ (S.weight_pos i).le
  exact mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left (S.σK i) S.tp.le) _)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (S.τH i) S.tp.le) _)
    (good S.tp.le S.t1 (S.HV.trans S.V1).le).le h₁.le

theorem neg_bound {d : ℝ} (hd : 0 < d) :
    1 - S.m ≤ S.high (-(1 / d)) * ((1 + S.K / d) * (1 + S.H / d)) := by
  rw [high,Finset.sum_mul,← S.unit]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := add_pos one_pos (div_pos (S.σp i) hd)
  have h₂ := add_pos_of_pos_of_nonneg one_pos (div_nonneg (S.τn i) hd.le)
  have h₃ := add_pos one_pos (div_pos S.Kp hd)
  rw [show 1- -(1 / d) * S.σ i = 1 + S.σ i / d by ring,
    show 1- -(1 / d) * S.τ i = 1 + S.τ i / d by ring,div_mul_eq_mul_div,le_div_iff₀ (mul_pos h₁ h₂)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add_right
    (div_le_div_of_nonneg_right (S.σK i) hd.le) _) (add_le_add_right
      (div_le_div_of_nonneg_right (S.τH i) hd.le) _) h₂.le h₃.le) (S.weight_pos i).le

theorem negative {d : ℝ} (hd : S.n ≤ d) :
    S.p * (1 - S.m) ≤ d + S.m * (S.K + S.H + S.K * S.H / d) := by
  have hp := S.np.trans_le hd
  have he := mul_pos S.mp (add_pos (add_pos S.Kp S.Hp) (div_pos (mul_pos S.Kp S.Hp) hp))
  rcases lt_or_ge d S.p with h|h
  · have hv := S.left_test hd h
    have h₁ := mul_le_mul_of_nonneg_left (S.neg_bound hp) (sub_nonneg.mpr h.le)
    have h₂ := mul_le_mul_of_nonneg_right hv
      (mul_pos (add_pos one_pos (div_pos S.Kp hp)) (add_pos one_pos (div_pos S.Hp hp))).le
    have h₃ := h₁.trans (by convert h₂ using 1; ring)
    generalize S.p = p, S.K = K, S.H = H at h₃ ⊢
    field_simp at h₃ ⊢
    linarith only [h₃]
  linarith only [h,he,mul_pos S.pp S.mp]

end Site

end
end SPR.N9.Billing

