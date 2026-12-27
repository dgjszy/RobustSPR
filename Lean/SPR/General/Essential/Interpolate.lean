import SPR.General.Essential.Balance
import SPR.General.Essential.Shifts
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adding one contact to a positive dependence

The derivative vanishes on nonnegative relations in a tangent direction.
Orient an arbitrary relation to be nonnegative at the extra node. Adding
a multiple of the old dependence proves compatibility for every relation.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]}

/-- The nonnegative relations all annihilate the displacement on this hyperplane. -/
def Tangent (K : RawBox n) (b : ℝ[X]) (N : RowSpace n →ₗ[ℝ] ℝ) : Prop :=
  ∀ d, N d = 0 → ∀ (ι : Type) [Fintype ι] (R : ι → Node K b) (u : ι → ℝ),
    (∀ i, 0 ≤ u i) → (∀ v, ∑ i, u i * rowDot (R i).row v = 0) →
    ∑ i, u i * pay b d (R i).x = 0

section

variable {ι : Type} [Fintype ι]

private theorem compatible (A : RowSpace n →ₗ[ℝ] (ι → ℝ)) (g : ι → ℝ)
    (h : ∀ u : ι → ℝ, (∀ v, ∑ i, u i * A v i = 0) → ∑ i, u i * g i = 0) :
    ∃ v, A v = g := by
  classical
  change g ∈ LinearMap.range A
  by_contra he
  obtain ⟨f, hf, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  have eq (r : ι → ℝ) : f r = ∑ i, f (Pi.single i 1) * r i := by
    have hr : r = ∑ i, r i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hr]
    simp [mul_comm]
  apply hf
  rw [eq]
  refine h _ fun v ↦ ?_
  rw [← eq, ← Submodule.mem_bot ℝ, ← hz]
  exact ⟨A v, ⟨v, rfl⟩, rfl⟩

private theorem nonnegative_extension (A : RowSpace n →ₗ[ℝ] (ι → ℝ)) (g w : ι → ℝ)
    (j : ι) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, i ≠ j → 0 < w i)
    (hz : ∀ v, ∑ i, w i * A v i = 0)
    (h : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ v, ∑ i, u i * A v i = 0) →
      ∑ i, u i * g i = 0) :
    ∃ v, A v = g := by
  classical
  have aux (u : ι → ℝ) (hu : 0 ≤ u j) (he : ∀ v, ∑ i, u i * A v i = 0) :
      ∑ i, u i * g i = 0 := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i ↦ -u i / w i)
      ⟨j, Finset.mem_univ _⟩
    let t := max 0 (-u k / w k)
    have hn (i) : 0 ≤ u i + t * w i := by
      by_cases hi : i = j
      · subst i
        exact add_nonneg hu (mul_nonneg (le_max_left _ _) (hw j))
      have hh := (div_le_iff₀ (hp i hi)).mp
        ((hk i (Finset.mem_univ _)).trans (le_max_right 0 _))
      exact neg_le_iff_add_nonneg'.mp hh
    have ht := h _ hn (by
      intro v
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, he, hz,
        mul_zero, add_zero])
    simpa only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      h w hw hz, mul_zero, add_zero] using ht
  apply compatible
  intro u he
  rcases le_total 0 (u j) with hu | hu
  · exact aux u hu he
  · simpa only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero] using
      aux (fun i ↦ -u i) (neg_nonneg.mpr hu) (by
        intro v
        simp only [neg_mul, Finset.sum_neg_distrib, he, neg_zero])

end

/-- A tangent direction can be reproduced by one numerator on all old
nodes and on an arbitrary additional node simultaneously. -/
theorem Balance.interpolate (D : Balance K b) {N : RowSpace n →ₗ[ℝ] ℝ}
    (ht : Tangent K b N) {d} (hd : N d = 0) (Z : Node K b) :
    ∃ v, rowDot Z.row v = pay b d Z.x ∧
      ∀ i, rowDot (D.node i).row v = pay b d (D.node i).x := by
  let R : Option (Fin D.count) → Node K b := fun i ↦ i.elim Z D.node
  let w : Option (Fin D.count) → ℝ := fun i ↦ i.elim 0 D.w
  let A : RowSpace n →ₗ[ℝ] (Option (Fin D.count) → ℝ) := {
    toFun v i := rowDot (R i).row v
    map_add' v u := by
      funext i
      simp [rowDot, mul_add, Finset.sum_add_distrib]
    map_smul' t v := by
      funext i
      simp [rowDot, mul_left_comm _ t, Finset.mul_sum] }
  obtain ⟨v, hv⟩ := nonnegative_extension A (fun i ↦ pay b d (R i).x) w none
    (by
      rintro (_ | i)
      · exact le_rfl
      · exact (D.pos i).le)
    (by
      rintro (_ | i) hi
      · exact (hi rfl).elim
      · exact D.pos i)
    (by
      intro v
      rw [Fintype.sum_option]
      change 0 * _ + ∑ i, D.w i * rowDot (D.node i).row v = 0
      rw [zero_mul, zero_add, D.total])
    (ht d hd _ R)
  exact ⟨v, congrFun hv none, fun i ↦ congrFun hv (some i)⟩

end

end SPR.General.Essential
