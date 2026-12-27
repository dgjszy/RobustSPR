import SPR.N9.Ratio.Cubic
import SPR.N8.Twin.Factor

/-!
# One negative root and a quadratic on the positive axis
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Filter Set Ratio SPR.N8.Twin

private theorem negative {R : ℝ[X]} (hp0 : 0 < R.coeff 3) (hd : R.natDegree = 3)
    (h₀ : 0 < R.eval 0) : ∃ r : ℝ, r < 0 ∧ R.IsRoot r := by
  let P := R.comp (-X)
  have hp : P.natDegree = 3 := by simp [P, natDegree_comp, hd]
  have hl : P.leadingCoeff = -(R.coeff 3) := by
    dsimp only [P]
    rw [leadingCoeff_comp (by simp), leadingCoeff, hd]
    norm_num
  have hol := P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (by rw [hp]; decide)) (hl.trans_le (neg_nonpos.mpr hp0.le))
  obtain ⟨x, hx, hPx⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hol.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  have hneg : R.eval (-x) < 0 := by simpa [P, eval_comp] using hPx
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (neg_nonpos.mpr hx.le) R.continuous.continuousOn
    (show 0 ∈ Icc (R.eval (-x)) (R.eval 0) from ⟨hneg.le, h₀.le⟩)
  exact ⟨r,hr.2.lt_of_ne (by intro e; rw [e] at he; exact h₀.ne' he),he⟩

structure Residual (p : ℝ[X]) where
  L : SPR.N8.Twin.Pair
  Λ : ℝ
  lp : 0 < Λ
  val : ∀ x, p.eval x = p.coeff 3 * L.val x * (x+Λ)

theorem cubic {p : ℝ[X]} (hp : Sheet p 3) (ht : 0 < p.coeff 3) (h₀ : 0 < p.eval 0) :
    Nonempty (Residual p) := by
  have hd := hp.degree.antisymm (le_natDegree_of_ne_zero ht.ne')
  obtain ⟨r,hr,he⟩ := negative ht hd h₀
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr he
  have hn : R ≠ 0 := by intro hz; rw [hR,hz,mul_zero] at h₀; simp at h₀
  have hd' : R.natDegree = 2 := by
    rw [hR,natDegree_mul (monic_X_sub_C r).ne_zero hn,natDegree_X_sub_C] at hd
    omega
  have hm : p.coeff 3 = R.coeff 2 := by
    simpa only [leadingCoeff,hd,hd'] using
      (show p.leadingCoeff = R.leadingCoeff by rw [hR,leadingCoeff_mul,
        (monic_X_sub_C r).leadingCoeff,one_mul])
  let m := -R.coeff 1/(2*p.coeff 3)
  let q := R.coeff 0/p.coeff 3
  have hv (x : ℝ) : p.eval x = p.coeff 3 * quad m q x * (x + -r) := by
    have hj : R.eval x = R.coeff 0 + R.coeff 1*x + R.coeff 2*x^2 := by
      rw [eval_eq_sum_range' (show R.natDegree < 3 by omega)]
      simp [Finset.sum_range_succ]
    conv => lhs; rw [hR,eval_mul,eval_sub,eval_X,eval_C,hj,← hm]
    unfold m q quad
    field_simp
    ring
  have hq : 0 < q := by
    apply div_pos _ ht
    rw [coeff_zero_eq_eval_zero]
    rw [hR,eval_mul,eval_sub,eval_X,eval_C] at h₀
    exact pos_of_mul_pos_right h₀ (sub_nonneg.mpr hr.le)
  have hnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ quad m q x := by
    have he' := hp.nonneg x hx
    rw [hv x] at he'
    exact nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left he' (by linarith)) ht
  exact ⟨⟨⟨m,q,hq,hnn⟩,-r,neg_pos.mpr hr,hv⟩⟩

end
end SPR.N9.Coda
