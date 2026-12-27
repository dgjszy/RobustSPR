import SPR.N8.Third.Strip
import Mathlib.Analysis.Polynomial.Basic

/-!
# Keeping a cubic residual on the physical half-axis

Factor a nonpositive real root from the monic cubic left after two
double zeros. The remaining monic quadratic is needed only on the
open positive ray. A comparison at two late poles supplies its early
bound by subtracting a square, without a complex root decomposition.
-/

namespace SPR.N8.Origin

open Polynomial Filter Set Third

noncomputable section

/-- A real monic quadratic in its ordinary coefficients. -/
def quad (m b t : ℝ) := t^2 + m*t + b

private theorem cubic_root {R : ℝ[X]} (hmonic : R.Monic) (hd : R.natDegree = 3)
    (h₀ : 0 ≤ R.eval 0) : ∃ r : ℝ, r ≤ 0 ∧ R.IsRoot r := by
  let P := R.comp (-X)
  have hp : P.natDegree = 3 := by simp [P, natDegree_comp, hd]
  have hl : P.leadingCoeff = -1 := by
    dsimp only [P]
    rw [leadingCoeff_comp (by simp), hd, hmonic.leadingCoeff]
    norm_num
  have hol := P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (by rw [hp]; decide)) (by rw [hl]; norm_num)
  obtain ⟨x, hx, hPx⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hol.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  have hneg : R.eval (-x) < 0 := by simpa [P, eval_comp] using hPx
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (neg_nonpos.mpr hx.le) R.continuous.continuousOn
    (show 0 ∈ Icc (R.eval (-x)) (R.eval 0) from ⟨hneg.le, h₀⟩)
  exact ⟨r,hr.2,he⟩

/-- No strict positivity of the residual at zero is assumed. -/
theorem split_cubic {R : ℝ[X]} (h : Sheet R 3) (ht : R.coeff 3 = 1) :
    ∃ r m b : ℝ, r ≤ 0 ∧ (∀ t, 0 < t → 0 ≤ quad m b t) ∧
      ∀ t, R.eval t = (t-r) * quad m b t := by
  have hd := h.degree.antisymm (le_natDegree_of_ne_zero h.top.ne')
  have hm : R.Monic := by rw [Monic,leadingCoeff,hd,ht]
  obtain ⟨r,hr,hroot⟩ := cubic_root hm hd h.zero
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hQ₀ : Q ≠ 0 := by intro he; exact hm.ne_zero (by simp [hQ,he])
  have hQd : Q.natDegree = 2 := by
    rw [hQ,natDegree_mul (monic_X_sub_C r).ne_zero hQ₀,natDegree_X_sub_C] at hd
    omega
  have hQm : Q.Monic := by
    unfold Monic at hm ⊢
    simpa only [hQ,leadingCoeff_mul,(monic_X_sub_C r).leadingCoeff,one_mul] using hm
  have hcoeff : Q.coeff 2 = 1 := hQd ▸ hQm.coeff_natDegree
  have heval (t : ℝ) : R.eval t = (t-r) * quad (Q.coeff 1) (Q.coeff 0) t := by
    rw [hQ,eval_mul,eval_sub,eval_X,eval_C,eval_eq_sum_range' (show Q.natDegree < 3 by omega)]
    congr 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hcoeff,quad]
    ring
  refine ⟨r,_,_,hr,?_,heval⟩
  intro t ht
  have hh := h.nonneg t ht
  rw [heval] at hh
  exact nonneg_of_mul_nonneg_right hh (sub_pos.mpr (hr.trans_lt ht))

variable {m b x i c j k h d : ℝ}

/-- Interpolation across the first pole. -/
theorem two_prices (hxi : x < i) (hic : i < c) (hi : 0 ≤ quad m b i) :
    c-x ≤ quad m b c / (c-i) + quad m b x / (i-x) := by
  rw [div_add_div _ _ (sub_pos.mpr hic).ne' (sub_pos.mpr hxi).ne',
    le_div_iff₀ (mul_pos (sub_pos.mpr hic) (sub_pos.mpr hxi))]
  unfold quad at *
  have hx := sub_pos.mpr (hxi.trans hic)
  linear_combination (c-x) * hi

/-- The ratio at j and k forces the quadratic above the early square. -/
theorem early_square (hxd : x < d) (hdj : d < j) (hjk : j < k)
    (hd : 0 ≤ quad m b d)
    (hr : quad m b j * (k - d) ^ 2 < quad m b k * (j - d) ^ 2) :
    (d - x) ^ 2 ≤ quad m b x := by
  by_contra! hn
  have h₀ : 0 < m+2*d := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hxd.le)
    unfold quad at hn hd
    linarith only [hn,hd]
  have h₁ : 0 ≤ (k-d)+(j-d) := add_nonneg (sub_nonneg.mpr (hdj.trans hjk).le)
    (sub_nonneg.mpr hdj.le)
  have h₂ : 0 ≤ (m+2*d)*(j-d)*(k-d) := by
    have hj := sub_pos.mpr hdj
    have hk := sub_pos.mpr (hdj.trans hjk)
    positivity
  have hh := mul_nonneg (sub_nonneg.mpr hjk.le) (add_nonneg (mul_nonneg hd h₁) h₂)
  unfold quad at hr hh
  linarith only [hr,hh]

/-- Re-express the late comparison with the harmonic coordinate d = jk/h. -/
theorem shifted_ratio (he : d * h = j * k)
    (hr : quad m b j * ((h - j) * k) ^ 2 < quad m b k * ((h - k) * j) ^ 2) :
    quad m b j * (k - d) ^ 2 < quad m b k * (j - d) ^ 2 := by
  refine lt_of_mul_lt_mul_right ?_ (sq_nonneg h)
  have hk : (h-j)*k = (k-d)*h := by linarith only [he]
  have hj' : (h-k)*j = (j-d)*h := by linarith only [he]
  rw [hk,hj',mul_pow,mul_pow,← mul_assoc,← mul_assoc] at hr
  exact hr

end
end SPR.N8.Origin
