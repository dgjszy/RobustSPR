import SPR.N8.Short33.Excess
import SPR.N8.High33.Actual

/-!
# The secant comparison forces a long interval
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

/-- Both remaining words have a long interval whenever their physical
angle respects the two last comparisons. -/
theorem angular_long (h : R.Angular) : 1 < R.C := by
  by_contra! hc
  obtain ⟨a, A, B, he, ha, hb, hf⟩ := H.choice
  have hl := H.ℓ_pos
  have hh := H.extra_pos.le
  have ht := H.necessary_margin (mul_pos H.α_pos H.tA_pos) (H.high_demand h hc)
  have hn := AngularTables33.excess_nonneg a H.Cp hc H.Upos H.U1 H.wp H.w1 H.mp H.m1
  simp only [H.C_U, R.n_eq, he] at hn
  change 0 ≤ Small33.excess R.C R.U₀ R.w R.m R.ℓ R.extra A B at hn
  rw [H.excess_eq hl hh ha hb hf] at hn
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht (H.D₁p hl hh ha hb))
    (H.D₂p hl hh)).not_ge hn

end Valid

end
end SPR.N8.Tail33
