import SPR.General.QuarticLift.Rows

/-!
# A compact scale for the last two numerator coefficients
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- The last two numerator coefficients are rescaled by ε. -/
def weight (ε : ℝ) (i : Fin (m + 5)) : ℝ := if i.val ≤ m + 2 then 1 else ε

def candidate (x : RowSpace (m + 4)) (ε : ℝ) : ℝ[X] :=
  polynomial (fun i ↦ weight (m := m) ε i * x i)

theorem candidate_eq (x : RowSpace (m + 4)) (ε : ℝ) :
    candidate x ε = polynomial (rest (rest x)) +
      C (ε * top (rest x)) * X ^ (m + 3) + C (ε * top x) * X ^ (m + 4) := by
  unfold candidate
  rw [peel, peel]
  have he : (fun i : Fin (m + 3) ↦ weight (m := m) ε i.castSucc.castSucc *
      x i.castSucc.castSucc) = rest (rest x) := by
    funext i
    have hi : i.val ≤ m + 2 := by omega
    simp [weight, hi, rest]
  change rest (rest (fun i ↦ weight (m := m) ε i * x i)) = rest (rest x) at he
  rw [he]
  simp [weight, top, rest]

theorem normalize {ε : ℝ} (he : 0 < ε) (hb : b ≠ 0)
    (hd : b.natDegree ≤ m + 4) (hn : ∀ j, 0 ≤ b.coeff j) :
    ∃ x ∈ stdSimplex ℝ (Fin (m + 5)), ∃ c : ℝ, 0 < c ∧ candidate x ε = C c * b := by
  let w : RowSpace (m + 4) := weight (m := m) ε
  have hw (i) : 0 < w i := by unfold w weight; split <;> positivity
  let u : RowSpace (m + 4) := fun i ↦ b.coeff i / w i
  have hu (i) : 0 ≤ u i := div_nonneg (hn _) (hw i).le
  let d := ∑ i, u i
  have hp : 0 < d := by
    apply Finset.sum_pos' (fun i _ ↦ hu i)
    refine ⟨⟨b.natDegree, by omega⟩, Finset.mem_univ _, div_pos ?_ (hw _)⟩
    exact (hn _).lt_of_ne (leadingCoeff_ne_zero.mpr hb).symm
  let x : RowSpace (m + 4) := fun i ↦ d⁻¹ * u i
  have hx : x ∈ stdSimplex ℝ (Fin (m + 5)) := by
    refine ⟨fun i ↦ mul_nonneg (inv_pos.mpr hp).le (hu i), ?_⟩
    unfold x
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨x, hx, d⁻¹, inv_pos.mpr hp, ?_⟩
  have hd' : (C d⁻¹ * b).natDegree ≤ m + 4 := (natDegree_C_mul_le ..).trans hd
  have hf : (fun i ↦ weight (m := m) ε i * x i) =
      (fun i : Fin (m + 5) ↦ (C d⁻¹ * b).coeff i) := by
    funext i
    change w i * (d⁻¹ * (b.coeff i / w i)) = _
    rw [coeff_C_mul, mul_left_comm, mul_div_cancel₀ _ (hw i).ne']
  unfold candidate
  rw [hf]
  exact numeratorPoly_eq_of_degree hd'

end
end SPR.General.QuarticLift
