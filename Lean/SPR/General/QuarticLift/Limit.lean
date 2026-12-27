import SPR.General.QuarticLift.Parameters
import SPR.General.QuarticLift.Tests

/-!
# The two contacts cannot lose the entire numerator in the limit
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)}

/-- A weak higher direction with the necessary slope inequality.
The two highest coefficients may vanish together. -/
def Direction (J : RawBox (m + 1)) : Prop :=
  ∃ b : ℝ[X], b ≠ 0 ∧ b.natDegree ≤ m + 2 ∧ (∀ j, 0 ≤ b.coeff j) ∧
    (∀ a, J.Contains a → ∀ w, 0 ≤ Segment.pairing a b w) ∧
    b.coeff (m + 1) ≤ rate J * b.coeff (m + 2)

private theorem face_data (hl : lower J < upper J) (x : RowSpace (m + 4))
    (hn : ¬ bad J (scale J) ((rate J, 0), x)) :
    let P := scale J
    let L := lower J
    let U := upper J
    let r := top (rest (rest x))
    let v := top x
    top (rest (rest (rest x))) = P * ((L + U) * r - 2 * L * U * v) ∧
      top (rest x) = P * (2 * r - (L + U) * v) := by
  apply contacts (lower_pos J) hl
  intro B hb u hu
  obtain ⟨a, ha, he, hp⟩ := endpoint J hb
  have ht : 0 ≤ high a x (rate J) (scale J) 0 u :=
    le_of_not_gt fun ht ↦ hn ⟨a, ha, .inr ⟨u, hu, ht⟩⟩
  rw [high_zero, he, hp, ← scale_eq J, rate] at ht
  exact ht

theorem necessary (hl : lower J < upper J)
    {x : RowSpace (m + 4)} (hx : x ∈ stdSimplex ℝ (Fin (m + 5)))
    (hn : ¬ bad J (scale J) ((rate J, 0), x)) : Direction J := by
  obtain ⟨hz, ht⟩ := face_data hl x hn
  let b := polynomial (rest (rest x))
  have hZ : b.coeff (m + 1) = top (rest (rest (rest x))) :=
    polynomial_coeff _ (Fin.last (m + 1)).castSucc
  have hr : b.coeff (m + 2) = top (rest (rest x)) := polynomial_coeff _ (Fin.last (m + 2))
  have hv : 0 ≤ top x := hx.1 _
  have hp := scale_pos J
  have hs := add_pos (lower_pos J) (upper_pos J)
  refine ⟨b, ?_, polynomial_degree_le _, ?_, ?_, ?_⟩
  · intro he
    have h0 : top (rest (rest x)) = 0 := by rw [← hr, he, coeff_zero]
    have h1 : 0 ≤ top (rest x) := hx.1 _
    rw [ht, h0] at h1
    have he' : top x = 0 := hv.antisymm' (by
      by_contra! h
      exact h1.not_gt (mul_neg_of_pos_of_neg hp
        (sub_neg.mpr (by rw [mul_zero]; exact mul_pos hs h))))
    apply Pole.polynomial_ne hx
    change polynomial x = 0
    rw [peel, peel, ht, h0, he']
    change b + _ + _ = 0
    simp [he]
  · intro j
    by_cases h : j < m + 3
    · rw [show b.coeff j = rest (rest x) ⟨j, h⟩ from polynomial_coeff (rest (rest x)) ⟨j, h⟩]
      exact hx.1 _
    rw [coeff_eq_zero_of_natDegree_lt ((polynomial_degree_le _).trans_lt (by omega))]
  · intro a ha w
    obtain ⟨v, hv, rfl⟩ := as_row ha
    exact le_of_not_gt fun ht ↦ hn ⟨v, hv, .inl ⟨w, by rw [low_zero]; exact ht⟩⟩
  rw [hZ, hr, hz, rate, mul_assoc (scale J)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (lower_pos J).le) (upper_pos J).le) hv)

end
end SPR.General.QuarticLift
