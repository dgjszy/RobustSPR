import SPR.N9.Recover115.Identity

/-!
# A single supporting position attains the exact minimum
-/
namespace SPR.N9.Recover115
noncomputable section

open SPR.N8

def test (t e k d z : ℝ) := 2*d*z + (Real.sqrt e + Real.sqrt (k-d*z^2))^2/t

theorem root {t e k d : ℝ} (ht : 0 < t) (he : 0 < e) (hk : 0 < k) (_hd : 0 < d) :
    ∃ z, 0 < z ∧ z < t ∧ e*z^2 = (k-d*z^2)*(t-z)^2 := by
  let f (w : ℝ) := e*w^2 - (k-d*w^2)*(t-w)^2
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by
    unfold f
    simp only [show (0:ℝ)^2=0 by norm_num,mul_zero,sub_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos hk (sq_pos_of_pos ht))
  have h₁ : 0 < f t := by
    unfold f
    simp only [sub_self,show (0:ℝ)^2=0 by norm_num,mul_zero,sub_zero]
    exact mul_pos he (sq_pos_of_pos ht)
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc ht.le hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f t) from ⟨h₀.le,h₁.le⟩)
  refine ⟨z,hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_,sub_eq_zero.mp h⟩
  · exact fun hn => h₀.ne ((congrArg f hn).trans h)
  · exact fun hn => h₁.ne' ((congrArg f hn.symm).trans h)

theorem equal {t e k d z : ℝ} (hz : 0 < z) (ht : z < t)
    (he : 0 < e) (hh : e*z^2 = (k-d*z^2)*(t-z)^2) :
    0 < k-d*z^2 ∧ test t e k d z = e/(t-z) + k/z + d*z := by
  have h := sub_pos.mpr ht
  have hp := hz.trans ht
  have hr : 0 < k-d*z^2 :=
    pos_of_mul_pos_left (hh ▸ mul_pos he (sq_pos_of_pos hz)) (sq_nonneg _)
  have hf : Real.sqrt e*z = Real.sqrt (k-d*z^2)*(t-z) := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) h.le)
      rw [mul_pow,mul_pow,Real.sq_sqrt he.le,Real.sq_sqrt hr.le,hh]
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hz.le)
    rw [mul_pow,mul_pow,Real.sq_sqrt he.le,Real.sq_sqrt hr.le,hh]
  refine ⟨hr,?_⟩
  unfold test
  field_simp
  linarith only [congrArg (fun x => t*z*x) (Real.sq_sqrt he.le),
    congrArg (fun x => t*(t-z)*x) (Real.sq_sqrt hr.le),
    congrArg (fun x => x^2) (sub_eq_zero.mpr hf)]

end
end SPR.N9.Recover115
