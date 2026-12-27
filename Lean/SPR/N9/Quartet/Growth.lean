import SPR.N8.Five.Fraction

/-!
# Two independent lower bounds on a rising product
-/

namespace SPR.N9.Quartet

noncomputable section


open SPR.N8.Five

/-- The unit-spaced secant and the second derivative reading pay for the same
derivative at the first contact. -/
def Growth (m p χ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < f m ∧ f m ≤ f p ∧ ∃ a b, HasDerivAt f a m ∧ HasDerivAt f b p ∧ 0 ≤ a ∧
    χ * a ≤ f p - f m ∧ χ ^ 2 * a ≤ b

namespace Growth

variable {m p χ : ℝ} {f g : ℝ → ℝ}

theorem mul (F : Growth m p χ f) (G : Growth m p χ g) :
    Growth m p χ (fun t => f t * g t) := by
  obtain ⟨hf,hi,a,b,ha,hb,h₀,h₁,h₂⟩ := F
  obtain ⟨hg,hj,c,d,hc,hd,g₀,g₁,g₂⟩ := G
  have hp := hf.trans_le hi
  have hq := hg.trans_le hj
  have hbp := (mul_nonneg (sq_nonneg χ) h₀).trans h₂
  have hdp := (mul_nonneg (sq_nonneg χ) g₀).trans g₂
  refine ⟨mul_pos hf hg,mul_le_mul hi hj hg.le hp.le,_,_,ha.mul hc,hb.mul hd,
    by positivity,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h₁ hg.le,mul_le_mul_of_nonneg_right g₁ hf.le,
      mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  linarith only [mul_le_mul h₂ hj hg.le hbp,mul_le_mul g₂ hi hf.le hdp]

theorem square (F : Growth m p χ f) : Growth m p χ (fun t => f t ^ 2) := by
  simpa only [pow_two] using F.mul F

theorem up (F : Growth m p χ f) : Up p f := by
  obtain ⟨hp,hi,a,b,ha,hb,h₀,h₁,h₂⟩ := F
  exact ⟨hp.trans_le hi,b,hb,(mul_nonneg (sq_nonneg χ) h₀).trans h₂⟩
end Growth

end
end SPR.N9.Quartet

