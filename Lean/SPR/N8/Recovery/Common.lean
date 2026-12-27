import SPR.N8.Recovery.Comparison

/-!
# Common boundary data for independently selected positive runs

No fixed selection across all shifts is needed. Two choices of
layers, cuts, subsequences and contacts over the same base give
the same retained fraction and unit reference. The ordered contact
sets themselves are not asserted to coincide.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (u v : Run K)

private theorem fraction_of_le (h : u.θ ≤ v.θ) : u.θ = v.θ := by
  obtain ⟨φ,hφ,⟨g⟩⟩ := u.select_track
  exact g.fraction_eq (v := v) h

/-- The retained fraction is determined by the base box alone. -/
theorem common_fraction : u.θ = v.θ := by
  rcases le_total u.θ v.θ with h|h
  · exact u.fraction_of_le v h
  · exact (v.fraction_of_le u h).symm

private theorem proportional_unit :
    ∃ c : ℝ, 0 < c ∧ v.b = c • u.b := by
  obtain ⟨φ,hφ,⟨g⟩⟩ := u.select_track
  have h : (u.subrun hφ).θ ≤ v.θ := (u.common_fraction v).le
  obtain ⟨c,hc⟩ := g.unique_polynomial (natDegree_numeratorPoly_le v.b) (g.weak_rows h)
  change numeratorPoly v.b = numeratorPoly u.b * C c at hc
  have hp := v.first_coeffs.1
  rw [hc,coeff_mul_C] at hp
  refine ⟨c,pos_of_mul_pos_right hp u.first_coeffs.1.le,?_⟩
  funext j
  rw [← coeff_numeratorPoly v.b j,hc,coeff_mul_C,coeff_numeratorPoly]
  exact mul_comm _ _

/-- Rigidity is literal equality after normalization in the original nine coordinates. -/
theorem common_reference : u.b = v.b := by
  obtain ⟨c,hc,he⟩ := u.proportional_unit v
  have h := v.unit
  rw [he,norm_smul,Real.norm_of_nonneg hc.le,u.unit,mul_one] at h
  rw [he,h,one_smul]

end
end SPR.N8.Shift.Run
