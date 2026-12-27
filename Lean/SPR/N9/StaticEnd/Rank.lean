import SPR.N9.StaticEnd.Hankel

/-!
# Uniqueness of the quartic in the five-dimensional Hankel test

For a primitive trial pair, every degree-eight polynomial is a
determinant against a quartic pair. Therefore a second null vector
gives the same ten weights up to scale. No rank computation is needed.
-/
namespace SPR.N9.StaticEnd.Grid.Fits
noncomputable section
open Polynomial SPR.General SPR.General.Loss

variable {L : Grid} {F G Z : ℝ[X]} (H : L.Fits F G)
include H

private theorem each {E O : ℝ[X]} (i : Fin 10) :
    (Z.eval (L.t i) / G.eval (L.t i) / L.den i) * (F * O - G * E).eval (L.t i) =
      -(L.mass Z i * L.b i * O.eval (L.t i)) - (Z * E).eval (L.t i) / L.den i := by
  obtain ⟨ha,hg⟩ := H.regular i
  have hd := L.nz i
  simp only [mass, eval_sub, eval_mul]
  field_simp
  linear_combination Z.eval (L.t i) * O.eval (L.t i) * H.eq i

private theorem annihilate (hc : IsCoprime F G) (hf : F.natDegree = 4)
    (hz : Z.natDegree ≤ 4) (hk : L.kernel Z) (p : ℝ[X]) (hp : p.natDegree ≤ 8) :
    ∑ i, Z.eval (L.t i) / G.eval (L.t i) / L.den i * p.eval (L.t i) = 0 := by
  obtain ⟨E,O,he,ho,rfl⟩ := bounded_bezout hc (by decide) hf H.degreeG hp
  simp_rw [H.each (Z := Z)]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hd : (Z * E).natDegree ≤ 8 := natDegree_mul_le.trans (Nat.add_le_add hz he)
  have h₁ : ∑ i, (Z * E).eval (L.t i) / L.den i = 0 :=
    sum_eval_div_nodeDenominator (k := 8) L.ordered.injective hd
  rw [h₁, sub_zero]
  exact neg_eq_zero.mpr (L.lift hk ho)

/-- The nonzero null vector G spans the entire quartic kernel. -/
theorem unique (hc : IsCoprime F G) (hf : F.natDegree = 4)
    (hz : Z.natDegree ≤ 4) (hk : L.kernel Z) :
    ∃ c : ℝ, Z = C c * G := by
  refine ⟨Z.eval (L.t 0) / G.eval (L.t 0), ?_⟩
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ L.ordered.injective
  · intro i
    have he := zero_moment_mul_nodeDenominator (k := 8)
      (μ := fun i => Z.eval (L.t i) / G.eval (L.t i) / L.den i)
      (v := L.t) (H.annihilate hc hf hz hk) i 0
    change _ / L.den i * L.den i = _ / L.den 0 * L.den 0 at he
    rw [div_mul_cancel₀ _ (L.nz i), div_mul_cancel₀ _ (L.nz 0)] at he
    rw [eval_mul, eval_C]
    exact (div_eq_iff (H.regular i).2).mp he
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (max_le hz ((natDegree_C_mul_le _ _).trans H.degreeG)) (by decide)

end
end SPR.N9.StaticEnd.Grid.Fits
