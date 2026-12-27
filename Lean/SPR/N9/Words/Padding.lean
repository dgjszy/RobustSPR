import SPR.N9.Words.Match

/-!
# Padding the endpoint slots of the ten-node table

A selected origin forces the weak lift to start at one quadrant.
A selected infinite endpoint forces degree at most eight. The corresponding
padding values preserve monotonicity, and neither can create a downward
height switch.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss

noncomputable section

variable {K : Box 9} {b : ℝ[X]} (B : ReferencePhase b) (R : Row K b)

/-- Indices 1 and 7 at selected endpoints are only for ordering. -/
def padded : ℕ :=
  if R.coord = 0 then 1 else if R.coord = 1 then 7 else R.cell B

theorem padded_zero (hz : R.coord = 0) : padded B R = 1 := by simp [padded,hz]

theorem padded_one (hz : R.coord = 1) : padded B R = 7 := by simp [padded,hz]

theorem padded_inner (hi : R.Inside) : padded B R = R.cell B := by
  rw [padded,if_neg hi.1.ne',if_neg hi.2.ne]

theorem degree_eight (h : Reference K b) (hz : b.coeff 9 = 0) : b.natDegree = 8 := by
  rcases h.degree_cases with hd | hd
  · exact hd
  · have hh := h.lead.1
    rw [leadingCoeff,hd,hz] at hh
    exact (lt_irrefl _ hh).elim

theorem padded_mono {S : Row K b} (h : Reference K b) (hlt : R.coord < S.coord) :
    padded B R ≤ padded B S := by
  have hr := hlt.trans_le S.axis.2
  have hs := R.axis.1.trans_lt hlt
  rcases eq_or_lt_of_le R.axis.1 with h₀ | h₀
  · rw [padded_zero B R h₀.symm]
    rcases lt_or_eq_of_le S.axis.2 with h₁ | h₁
    · have hi : S.Inside := ⟨hs,h₁⟩
      rw [padded_inner B S hi]
      have hh := (S.cell_range B h hi).1
      rwa [if_pos (B.hasOrigin.mpr (R.origin h₀.symm).1)] at hh
    · rw [padded_one B S h₁]
      decide
  have hi : R.Inside := ⟨h₀,hr⟩
  rw [padded_inner B R hi]
  rcases lt_or_eq_of_le S.axis.2 with h₁ | h₁
  · have hj : S.Inside := ⟨hs,h₁⟩
    rw [padded_inner B S hj]
    exact R.cell_mono B h hi hj hlt
  · rw [padded_one B S h₁]
    have he := (R.cell_range B h hi).2
    rw [degree_eight h (S.infinity h₁).1] at he
    omega

theorem padded_step {S : Row K b} (h : Reference K b) (hlt : R.coord < S.coord)
    (hp : 0 < R.scale) (hm : S.scale < 0) : padded B R < padded B S := by
  have hi : R.Inside :=
    ⟨lt_of_le_of_ne R.axis.1 (fun he ↦ hp.not_gt (R.origin he.symm).2),hlt.trans_le S.axis.2⟩
  have hj : S.Inside :=
    ⟨R.axis.1.trans_lt hlt,lt_of_le_of_ne S.axis.2 (fun he ↦ hm.not_gt (S.infinity he).2)⟩
  rw [padded_inner B R hi,padded_inner B S hj]
  exact R.switch B h hi hj hlt hp hm

theorem padded_lower (h : Reference K b) (hs : R.scale < 0) : 1 ≤ padded B R := by
  rcases eq_or_lt_of_le R.axis.1 with h₀ | h₀
  · exact (padded_zero B R h₀.symm).ge
  have hi : R.Inside := ⟨h₀,lt_of_le_of_ne R.axis.2 (fun he ↦ hs.not_gt (R.infinity he).2)⟩
  rw [padded_inner B R hi]
  exact R.first_bound B h hi hs

theorem padded_upper (h : Reference K b) : padded B R ≤ 8 ∧
    (0 < R.scale → padded B R ≤ 7) := by
  rcases eq_or_lt_of_le R.axis.1 with h₀ | h₀
  · rw [padded_zero B R h₀.symm]
    exact ⟨by decide,fun _ ↦ by decide⟩
  rcases lt_or_eq_of_le R.axis.2 with h₁ | h₁
  · have hi : R.Inside := ⟨h₀,h₁⟩
    rw [padded_inner B R hi]
    have hd := h.degree
    have hr := (R.cell_range B h hi).2
    refine ⟨by omega,fun hs ↦ ?_⟩
    have hh := R.source_range B h hi
    rw [Row.sourceCell,if_pos hs] at hh
    omega
  · rw [padded_one B R h₁]
    exact ⟨by decide,fun _ ↦ le_rfl⟩

end
end SPR.N9

