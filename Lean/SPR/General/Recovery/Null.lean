import SPR.General.Recovery.Form

/-!
# A nonzero endpoint perturbation preserving a finite list of observations
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Prescribe the two boundary equations at m nodes, preserve the frozen
coefficients as equalities, and fix the lower constant as a scale. -/
private def observe (A B : Fin m → Ends n →ₗ[ℝ] ℝ) (D : Finset (Fin (n + 1))) :
    Ends n →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) × (D → ℝ) × ℝ where
  toFun u := (fun i ↦ A i u,fun i ↦ B i u,fun i ↦ u.1 i - u.2 i,u.1 0)
  map_add' u v := by
    ext <;> simp
    ring
  map_smul' r u := by
    ext <;> simp
    ring

theorem invisible (A B : Fin m → Ends n →ₗ[ℝ] ℝ) (S : Finset (Fin (n + 1)))
    (hm : 2 * m < n + S.card) :
    ∃ u : Ends n, u ≠ 0 ∧ (∀ i, A i u = 0 ∧ B i u = 0) ∧
      (∀ i, i ∉ S → u.1 i = u.2 i) ∧ u.1 0 = 0 := by
  have hi : ¬ Function.Injective (observe A B Sᶜ) := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    simp only [Ends,RowSpace,Module.finrank_prod,Module.finrank_pi_fintype,
      Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Fintype.card_coe,smul_eq_mul,mul_one,Finset.card_compl] at hd
    have hs : S.card ≤ n + 1 := by simpa using S.card_le_univ
    omega
  rw [Function.Injective] at hi
  push Not at hi
  obtain ⟨x,y,he,hxy⟩ := hi
  have hz : observe A B Sᶜ (x - y) = 0 := by rw [map_sub,he,sub_self]
  have hl : (fun i ↦ A i (x - y)) = 0 := congrArg Prod.fst hz
  have hr : (fun i ↦ B i (x - y)) = 0 := congrArg (fun z ↦ z.2.1) hz
  have hf : (fun i : ↥Sᶜ ↦ (x - y).1 i - (x - y).2 i) = 0 :=
    congrArg (fun z ↦ z.2.2.1) hz
  refine ⟨x - y,sub_ne_zero.mpr hxy,fun i ↦ ⟨congrFun hl i,congrFun hr i⟩,?_,?_⟩
  · exact fun i h ↦ sub_eq_zero.mp (congrFun hf ⟨i,Finset.mem_compl.mpr h⟩)
  exact congrArg (fun z ↦ z.2.2.2) hz

end
end SPR.General.Recovery
