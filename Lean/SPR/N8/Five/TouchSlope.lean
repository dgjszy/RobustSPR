import SPR.N8.Five.Actual

/-!
# Identification of derivatives using the true contact inequalities
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Data

variable (B : Data)

open Filter Topology

/-- Divide the contact inequality locally. It suffices for the weight to
be positive strictly to the right of y. -/
theorem slope_eq {f g W S : ℝ → ℝ} {t a b : ℝ} (ht : B.y < t)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (hw : ∀ z, B.y < z → 0 < W z)
    (he : ∀ z, B.y < z → W z * f z = S z)
    (hh : ∀ z, B.y < z → W z * g z = -(B.δ * B.X z * B.E.eval z))
    (hp : ∀ z, 0 < z → 0 ≤ S z + B.δ * B.X z * B.E.eval z)
    (hz : S t + B.δ * B.X t * B.E.eval t = 0) : a = b := by
  have hm : IsLocalMin (fun z => f z-g z) t := by
    have h₀ : f t = g t := by
      apply mul_left_cancel₀ (hw t ht).ne'
      rw [he t ht,hh t ht]
      linarith only [hz]
    filter_upwards [lt_mem_nhds ht] with z hu
    simp only [h₀,sub_self,sub_nonneg]
    apply le_of_mul_le_mul_left _ (hw z hu)
    rw [he z hu,hh z hu]
    linarith only [hp z (B.ypos.trans hu)]
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hf.sub hg))

end Data

end
end SPR.N8.Five
