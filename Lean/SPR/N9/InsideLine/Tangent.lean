import SPR.N9.InsideLine.Physical
import SPR.N9.TwelveSingle.Slope

/-!
# A derivative of the same width enters both interior bounds

No centre or leading normalization survives in the reduced estimates.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

def firstRate := 2 / (C.a - C.τ) + C.charge + Middle.slope C.E C.τ - 1 / (C.r - C.τ)

theorem leg_pos : 0 < C.initialLeg :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr C.τr) (sub_pos.mpr C.τs))
    (sub_pos.mpr C.τh')) (sub_pos.mpr C.τl)

theorem inner_tangent {hs : C.row = 6} {L : Twin.Pair} (hu : C.Upper hs L)
    {t : ℝ} (ht : t = C.a ∨ t = C.b) :
    C.initialLeg * (1 + (t - C.τ) * C.firstRate + (t - C.τ) ^ 2 / L.val C.τ) < C.innerLeg t := by
  have hp := C.center_pos hu
  have hs' : C.firstRate = C.initialSlope L := by
    unfold firstRate
    linarith only [C.match_head hu]
  have he : (1 + (t - C.τ) * C.firstRate + (t - C.τ) ^ 2 / L.val C.τ) * L.val C.τ = L.val t := by
    rw [hs', initialSlope, add_mul, add_mul, mul_assoc (t - C.τ), div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
    unfold Twin.Pair.val Twin.quad
    ring
  apply (mul_lt_mul_iff_left₀ hp).mp
  rw [mul_assoc, he]
  exact C.inside_at hu ht

/-- Necessary tests on the original widths in both orientations.
The positive quadratic contribution is dropped only after comparing. -/
theorem two_tangents (hs : C.row = 6) :
    C.initialLeg * (1 + (C.a - C.τ) * C.firstRate) < C.innerLeg C.a ∧
      C.initialLeg * (1 + (C.b - C.τ) * C.firstRate) < C.innerLeg C.b := by
  obtain ⟨L, hu, _⟩ := C.inside_two hs
  have e (t : ℝ) (ht : t = C.a ∨ t = C.b) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) (C.center_pos hu).le)) C.leg_pos.le).trans_lt
        (C.inner_tangent hu ht)
  exact ⟨e _ (Or.inl rfl), e _ (Or.inr rfl)⟩

end
end SPR.N9.Pole44.Chart
