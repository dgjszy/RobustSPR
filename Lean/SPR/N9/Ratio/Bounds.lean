import SPR.N9.Ratio.Residual

/-!
# Bounds from nonnegative coefficients and from saturated spectra

The affine residual may be constant, have zero intercept, or have both
coefficients positive. All bounds concern positive reading points.
-/

namespace SPR.N9.Ratio

open Polynomial SPR.General.RadiusBound

variable {m k : ℕ} {p : ℝ[X]} {x y : ℝ} {r : Fin k → ℝ}

theorem coeff_bounds (hc : ∀ j, 0 ≤ p.coeff j) (hd : p.natDegree ≤ m)
    (hx : 0 < x) (hxy : x < y) (hp : 0 < p.eval x) :
    0 ≤ growth x y p ∧ growth x y p ≤ m * step x y 0 := by
  have hy := hx.trans hxy
  have hm : p.eval x ≤ p.eval y := by
    rw [eval_eq_sum_range,eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.le hxy.le i) (hc i)
  refine ⟨change_nonneg hp hm,?_⟩
  have he : p.eval y * x^m ≤ p.eval x * y^m := by
    rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hc i)
    have hi' : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hi',pow_add]
    conv_rhs => rhs; rw [← Nat.add_sub_of_le hi',pow_add]
    rw [← mul_assoc,← mul_assoc,mul_comm (y^i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le _) (by positivity)
  have hpy := hp.trans_le hm
  have hl := Real.log_le_log (mul_pos hpy (pow_pos hx _)) he
  rw [Real.log_mul hpy.ne' (pow_pos hx _).ne',Real.log_mul hp.ne' (pow_pos hy _).ne',
    Real.log_pow,Real.log_pow] at hl
  unfold growth step changeLog
  rw [sub_zero,sub_zero]
  linarith

theorem Sheet.affine (h : Sheet p 1) : ∀ j, 0 ≤ p.coeff j := by
  have hc : 0 ≤ p.coeff 0 := by rw [coeff_zero_eq_eval_zero]; exact h.nonneg 0 le_rfl
  intro j
  rcases j with _ | j
  · exact hc
  by_cases hj : j = 0
  · subst j
    change 0 ≤ p.coeff 1
    by_contra! he
    let t := (p.coeff 0 + 1) / (-p.coeff 1)
    have hn := h.nonneg t (div_nonneg (by linarith) (neg_nonneg.mpr he.le))
    have heq : p.eval t = p.coeff 1 * t + p.coeff 0 := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.degree]
      simp only [eval_add,eval_mul,eval_X,eval_C]
    rw [heq] at hn
    have ht : (-p.coeff 1) * t = p.coeff 0 + 1 := mul_div_cancel₀ _ (neg_ne_zero.mpr he.ne)
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega))]

theorem saturated (hs : Sheet p (2 * k + 1)) (hr : Function.Injective r)
    (hpos : ∀ i, 0 < r i) (hz : ∀ i, p.eval (r i) = 0)
    (hx : 0 < x) (hxy : x < y) (hpx : 0 < p.eval x) (hpy : 0 < p.eval y) :
    2 * ∑ i, step x y (r i) ≤ growth x y p ∧
      growth x y p ≤ 2 * ∑ i, step x y (r i) + step x y 0 := by
  have h (t : ℝ) (ht : 0 < p.eval t) (i) : t ≠ r i := fun he ↦ ht.ne' (he ▸ hz i)
  obtain ⟨q,hq,hsq⟩ := hs.divide hr hpos hz
  have hp (t : ℝ) (ht : 0 < p.eval t) : 0 < q.eval t := by
    rw [hq,eval_mul,eval_pow] at ht
    exact pos_of_mul_pos_right ht (sq_nonneg _)
  have hb := coeff_bounds hsq.affine hsq.degree hx hxy (hp x hpx)
  have hn (t : ℝ) (ht : 0 < p.eval t) : ((nodeProduct r)^2).eval t ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (nodes_ne (h t ht))
  rw [hq,growth_mul (hn x hpx) (hn y hpy) (hp x hpx).ne' (hp y hpy).ne',
    growth_sq,node_growth (h x hpx) (h y hpy)]
  simp only [Nat.cast_one,one_mul] at hb
  exact ⟨le_add_of_nonneg_right hb.1,add_le_add_right hb.2 _⟩

end SPR.N9.Ratio

