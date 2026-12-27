import SPR.N9.TwinFee.Rates

/-!
# A shared low-root payment with the exact displaced-pole term
-/
namespace SPR.N9.TwinFee
noncomputable section

open SecPair RightPair

variable (P : Span) {α ρ π i m β τ : ℝ}

def bonus (P : Span) (i m : ℝ) := (m - i) / ((P.q - i) * (P.q - m))

theorem credit {F : Jet} (hf : Rate P F τ) (ht : 0 ≤ τ)
    (ha : 0 ≤ α) (har : α ≤ ρ) (hi : ρ ≤ i) (hm : i ≤ m) (hp : m < P.p)
    (ho : 0 ≤ π) (he : β = α + i - ρ - π) :
    Rate P (F * ((P.shift 0 * (P.shift α)⁻¹) *
      ((P.shift ρ * (P.shift i)⁻¹) * (P.shift i * (P.shift m)⁻¹))))
      (τ + bonus P i m + β / P.q^2) := by
  have hip := hm.trans_lt hp
  have hrp := hi.trans_lt hip
  have b₁ := Rate.initial (P := P) le_rfl ha (har.trans_lt hrp)
  have b₂ := Rate.initial (ha.trans har) hi hip
  have b₃ := Rate.ratio hm hp
  have hq := sub_pos.mpr (hip.trans P.lt)
  have hv := sub_pos.mpr (hp.trans P.lt)
  have hx := sub_nonneg.mpr hi
  have hy := sub_nonneg.mpr hm
  have h₀ := Rate.product b₁ (Rate.product b₂ b₃ (by positivity) (by positivity))
    (by simp only [sub_zero]; positivity) (by positivity)
  refine Rate.relax (Rate.product hf h₀ ht
    (by simp only [sub_zero]; positivity)) ?_
  unfold bonus
  simp only [he,sub_div,add_div,sub_zero]
  linarith only [div_nonneg ho (sq_nonneg P.q)]

end
end SPR.N9.TwinFee
