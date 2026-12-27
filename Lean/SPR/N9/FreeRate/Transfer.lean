import SPR.N9.FreeRate.Floor

/-!
# One uniform price for all positive tests
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {p P T τ t Q q : ℝ}

private theorem charge_compare (hp : 0 ≤ p) (hpp : p ≤ P) (hτ : p ≤ τ)
    (hT : τ ≤ T) (ht : 0 < t) (hq : 4 * q ≤ (τ - p)^2) (hQ : (T - P)^2 ≤ Q) :
    p + q / (t + τ) ≤ P + Q / (t + T) := by
  have ha := hp.trans hτ
  have hb := ha.trans hT
  have hu : q / (t + τ) ≤ (T - p)^2 / (4 * (t + T)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc, mul_comm q]
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
    rw [← sub_nonneg]
    have h : 0 ≤ (T - τ) * ((T - p) * (t + τ) + (τ - p) * (t + p)) := by
      have := sub_nonneg.mpr hT
      have := sub_nonneg.mpr hτ
      have := sub_nonneg.mpr (hτ.trans hT)
      positivity
    convert h using 1
    ring
  refine (add_le_add le_rfl hu).trans ?_
  have h : 0 < t + T := by positivity
  have hdiff := mul_nonneg (sub_nonneg.mpr hpp)
    (show 0 ≤ 4 * t + 2 * T + P + p from by linarith)
  have h' : 0 < 4 * (t + T) := by positivity
  rw [← le_sub_iff_add_le',div_le_iff₀ h']
  have he : (P + Q / (t + T) - p) * (4 * (t + T)) = (P - p) * (4 * (t + T)) + 4 * Q := by
    field_simp
    ring
  rw [he]
  linarith only [hdiff,hQ,sq_nonneg (T - P)]


namespace Pair
variable (B : Pair)

theorem debit_floor (hτ : B.τ ≤ T) (hT : T ≤ B.K) (ht : 0 < t) :
    B.charge t ≤ debit B.k B.n B.K T t := by
  have hp := sub_pos.mpr B.rK
  have hs := B.sp
  have h := B.tp
  have hh := h.le.trans hτ
  have hq := B.qp
  let R := space B.k B.n B.K T
  have hR : 0 < R := space_pos B.kp B.np B.Kp hh
  let P := min T (B.K - R)
  have h₁ : B.K - B.r ≤ B.τ := by linarith only [B.early,hs]
  have h₂ : B.K - B.r ≤ P := le_min (h₁.trans hτ)
    (sub_le_sub_left (B.space_floor hτ hT) _)
  have h₃ : T - P ≤ R := by
    unfold P
    rcases le_total T (B.K - R) with ha | ha
    · rw [min_eq_left ha]; linarith
    · rw [min_eq_right ha]; linarith
  have h₄ := (pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left T (B.K - R))) h₃ 2).trans
    (square_pay B.kp B.kn B.Kp hh hT)
  have h₅ := B.sum.trans (pow_le_pow_left₀ (sub_nonneg.mpr B.early)
    (show B.τ - B.s - (B.K - B.r) ≤ B.τ - (B.K - B.r) by linarith) 2)
  have step := charge_compare hp.le h₂ h₁ hτ ht h₅ h₄
  rw [debit_form B.kp B.kn B.Kp hh ht]
  exact (div_le_div_of_nonneg_right (step.trans (add_le_add (min_le_right _ _) le_rfl))
    (show 0 ≤ t + B.s by positivity)).trans
    (div_le_div_of_nonneg_left (by exact le_trans (by positivity) (step.trans
      (add_le_add (min_le_right _ _) le_rfl))) ht (le_add_of_nonneg_right hs))

theorem bid_lower (hT : T = B.τ ∨ B.τ ≤ T ∧ T ≤ B.K) (ht : 0 < t) :
    bid B.k B.n B.K T t ≤ B.rate t := by
  have key : space B.k B.n B.K T ≤ B.r ∧ B.charge t ≤ debit B.k B.n B.K T t := by
    rcases hT with rfl | h'
    · exact ⟨B.space_actual,B.debit_actual ht⟩
    exact ⟨B.space_floor h'.1 h'.2,B.debit_floor h'.1 h'.2 ht⟩
  have hp := sub_pos.mpr B.rK
  have ha := B.tp
  have hs := B.sp
  have hq := B.qp
  have hh : 0 ≤ T := by
    rcases hT with rfl | h'
    · exact ha.le
    exact ha.le.trans h'.1
  exact div_le_div₀ (le_trans (add_nonneg B.np.le B.rp.le) B.bottom)
    ((add_le_add le_rfl key.1).trans B.bottom)
    (by unfold charge; positivity) (add_le_add le_rfl key.2)

end Pair

end SPR.N9.FreeRate
end
