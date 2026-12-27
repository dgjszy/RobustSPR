import SPR.N8.Origin.Budget
import SPR.N8.Reflection.Low

/-!
# The two seventh-degree spectra of the last origin word

Work at the original squared frequencies. In the upper spectrum
the residual cubic is monic because the even end is monic. In the
lower spectrum only positivity of its seventh coefficient is needed.
-/

namespace SPR.N8.Witness.OneEnd

open Polynomial SPR.General SPR.General.RadiusBound View Third

noncomputable section

variable {K : Box 8} {W : Witness K} (R : W.OneEnd false)

theorem upper_top : (R.sheet true).coeff 7 = 1 := by
  have he : R.sheet true = R.lowSheet true := by
    apply Polynomial.funext
    intro t
    simp only [eval_sheet,lowSheet,eval_sub,eval_mul,eval_polar,oddTerm,ev,od,triple,
      Bool.false_eq_true,↓reduceIte]
  rw [he,← (R.low_monic true).2]
  exact (R.low_monic true).1.coeff_natDegree

/-- The quadratic estimate is retained for the nonpositive-root case too. -/
theorem quadratic {f g : ℝ} (hf : 0 < f) (hfg : f < g) (zf : (R.sheet true).eval f = 0)
    (zg : (R.sheet true).eval g = 0) :
    ∃ u m v : ℝ, u ≤ 0 ∧ (∀ t, 0 < t → 0 ≤ Origin.quad m v t) ∧
      ∀ t, (R.sheet true).eval t = (t - u) * Origin.quad m v t * ((t - f) * (t - g)) ^ 2 := by
  obtain ⟨Q,hQ,eQ⟩ := (R.properties true).upper hf hfg zf zg
  have he : R.sheet true = Q * (pair f g)^2 := by
    apply Polynomial.funext
    intro t
    rw [eQ,eval_mul,eval_pow,pair_eval]
  have h₄ : ((pair f g)^2).natDegree = 4 := by rw [natDegree_pow,pair_degree]
  have hl : ((pair f g)^2).coeff 4 = 1 := by
    rw [← h₄]
    exact (((monic_X_sub_C f).mul (monic_X_sub_C g)).pow 2).coeff_natDegree
  have hh := R.upper_top
  rw [he,show 7 = 3+4 by rfl,coeff_mul_add_eq_of_natDegree_le hQ.degree h₄.le,hl,mul_one] at hh
  obtain ⟨u,m,v,hu,hq,h⟩ := Origin.split_cubic hQ hh
  exact ⟨u,m,v,hu,hq,fun t ↦ by rw [eQ,h]⟩

theorem head_zero : (oddTerm W false).eval (W.band false 1 true) = 0 := by
  rw [oddTerm,eval_mul,eval_mul,W.band_odd_zero false 1 true (by decide),mul_zero,mul_zero]

/-- The weak pole i is strictly later than the first upper odd root.
Equality would force the factored lower spectrum to vanish at i. -/
theorem before_first {b c h l d : ℝ} (hib : R.root 1 < b) (hbc : b < c) (hch : c < h)
    (hl : 0 < l) (hd : 0 ≤ d)
    (hs : ∀ t, (R.sheet false).eval t = (l * t + d) * (h - t) ^ 2 * ((t - b) * (t - c)) ^ 2) :
    W.band false 1 true < R.root 1 := by
  have he : W.band false 1 true ≤ R.root 1 := (W.weak_bracket 1 true _).1 (R.level 1)
  apply he.lt_of_ne
  intro hz
  have hy := head_zero (W := W)
  rw [hz] at hy
  have hh := hs (R.root 1)
  rw [eval_sheet,triple,hy,sub_self,zero_mul,zero_mul,zero_mul,sub_zero] at hh
  have hp := add_pos_of_pos_of_nonneg (mul_pos hl (R.root_pos 1)) hd
  have ht := sq_pos_of_pos (sub_pos.mpr (hib.trans (hbc.trans hch)))
  have hq := mul_pos_of_neg_of_neg (sub_neg.mpr hib) (sub_neg.mpr (hib.trans hbc))
  exact (mul_pos (mul_pos hp ht) (sq_pos_of_pos hq)).ne hh

end
end SPR.N8.Witness.OneEnd
