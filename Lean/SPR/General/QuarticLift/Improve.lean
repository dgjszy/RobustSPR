import SPR.General.QuarticLift.Adjustment
import SPR.General.QuarticLift.Slope

/-!
# A small correction which moves both slope inequalities inward
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)}

private theorem correction (J : RawBox (m + 1)) :
    ∃ f : ℝ[X], f.natDegree ≤ m + 2 ∧ f.coeff (m + 2) = 1 ∧ Friendly J f ∧
      scale J * upper J < f.coeff (m + 1) ∧ f.coeff (m + 1) < rate J := by
  have h : scale J * upper J < rate J := by
    unfold rate
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (lower_pos J)) (scale_pos J)
  obtain ⟨Z, hz, hv⟩ := exists_between h
  let f : ℝ[X] := 1 + C Z * X ^ (m + 1) + X ^ (m + 2)
  have hd : f.natDegree ≤ m + 2 := by
    unfold f
    compute_degree!
  have hh : f.coeff (m + 2) = 1 := by simp [f, coeff_C_mul, coeff_X_pow, coeff_one]
  have hZ : f.coeff (m + 1) = Z := by simp [f, coeff_C_mul, coeff_X_pow, coeff_one]
  refine ⟨f, hd, hh, ?_, by rwa [hZ], by rwa [hZ]⟩
  obtain ⟨r, hr⟩ := tail_pos (J := J) hd (by rw [hh]; norm_num) (by rwa [hh, hZ, mul_one])
  refine ⟨r, fun a ha w hw ↦ ?_⟩
  rcases hw with rfl|hle
  · have hp : 0 < a.coeff 0 := J.coeff_pos ha 0
    simpa [f, Segment.pairing, Segment.value] using hp
  exact hr a ha w hle

theorem improve (hd : b.natDegree ≤ m + 2) (hp : 0 ≤ b.coeff (m + 2))
    (hw : ∀ a, J.Contains a → ∀ w, 0 ≤ Segment.pairing a b w)
    (ht : ∀ a, J.Contains a → ∀ w, w ≠ 0 → 0 < Segment.pairing a b w)
    (hz : b.coeff (m + 1) ≤ rate J * b.coeff (m + 2)) : Strict J := by
  obtain ⟨f, hf, he, h, h₁, h₂⟩ := correction J
  obtain ⟨d, hδ, hg⟩ := adjust f h hw ht
  have hc := upper_slope hd hw
  let g := b + C d * f
  have hg' (j) : g.coeff j = b.coeff j + d * f.coeff j := by simp [g]
  have hg₂ : 0 < g.coeff (m + 2) := by
    rw [hg', he, mul_one]
    exact add_pos_of_nonneg_of_pos hp hδ
  have hdeg : g.natDegree ≤ m + 2 := (natDegree_add_le ..).trans
    (max_le hd ((natDegree_C_mul_le ..).trans hf))
  refine ⟨g, hdeg.antisymm (le_natDegree_of_ne_zero hg₂.ne'), hg₂, hg, ?_, ?_⟩
  · rw [hg', hg', he]
    linarith only [hc, mul_lt_mul_of_pos_left h₁ hδ]
  rw [hg', hg', he]
  linarith only [hz, mul_lt_mul_of_pos_left h₂ hδ]

end
end SPR.General.QuarticLift
