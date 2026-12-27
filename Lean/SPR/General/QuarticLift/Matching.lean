import SPR.General.QuarticLift.Positive
import SPR.General.QuarticLift.Parameters
import SPR.General.QuarticLift.Tests

/-!
# The open slope interval always matches both high contacts
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)} {R : ℝ}

/-- A higher numerator strict at every finite frequency whose last
two coefficients are strictly inside the matching interval. -/
def Strict (J : RawBox (m + 1)) : Prop :=
  ∃ h : ℝ[X], h.natDegree = m + 2 ∧ 0 < h.coeff (m + 2) ∧
    (∀ a, J.Contains a → ∀ w, 0 < Segment.pairing a h w) ∧
    scale J * upper J * h.coeff (m + 2) < h.coeff (m + 1) ∧
    h.coeff (m + 1) < rate J * h.coeff (m + 2)

/-- The two strict limits and a nonvanishing last coefficient. -/
structure Match (J : RawBox (m + 1)) (x : RowSpace (m + 4)) (R P : ℝ) : Prop where
  last : 0 < top x
  old : ∀ v ∈ Icc J.lower J.upper, ∀ w : ℝ, 0 < low v x R P 0 w
  far : ∀ v ∈ Icc J.lower J.upper, ∀ u : ℝ, 0 ≤ u → 0 < high v x R P 0 u

theorem matching (hl : lower J < upper J) (hs : Strict J)
    (hr : rate J < R) (hr' : R < 2 * scale J * upper J) :
    ∃ x, Match J x R (scale J) := by
  obtain ⟨b, hd, hp, hw, h₁, h₂⟩ := hs
  let r := b.coeff (m + 2)
  let Z := b.coeff (m + 1)
  let v := (rate J * r - Z) / (2 * prev J)
  let T := scale J * (2 * r - (lower J + upper J) * v)
  have hv : 0 < v := div_pos (sub_pos.mpr h₂) (mul_pos two_pos (prev_pos J))
  have he : Z = scale J * ((lower J + upper J) * r - 2 * lower J * upper J * v) := by
    have hh : v * (2 * prev J) = rate J * r - Z :=
      div_mul_cancel₀ _ (mul_pos two_pos (prev_pos J)).ne'
    rw [← scale_eq J, rate] at hh
    linear_combination hh
  have ht : 2 * upper J * v < r := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (scale_pos J) (lower_pos J)).le
    change scale J * upper J * r < Z at h₁
    rw [he] at h₁
    linarith only [h₁]
  let y : RowSpace (m + 2) := fun i ↦ b.coeff i
  let x : RowSpace (m + 4) := Fin.snoc (Fin.snoc y T) v
  have hx : rest (rest x) = y := by funext i; simp [rest, x]
  have hv' : top x = v := by simp [top, x]
  have ht' : top (rest x) = T := by simp [top, rest, x]
  refine ⟨x, by rw [hv']; exact hv, ?_, ?_⟩
  · intro a ha w
    rw [low_zero, hx, show polynomial y = b from numeratorPoly_eq_of_degree hd.le]
    exact hw _ (member ha) w
  intro a ha u hu
  rw [high_zero, hx, hv', ht']
  have ha₀ : 0 < top (rest a) := (J.positive _).trans_le (ha.1 _)
  have ha₁ : top (rest a) ≤ scale J * lower J * upper J := by
    rw [scale_eq]
    exact ha.2 _
  exact face_pos (lower_pos J) hl (scale_pos J) ha₀ ha₁ (ha.1 _) (ha.2 _)
    hv ht he rfl hr hr' hu

end
end SPR.General.QuarticLift
