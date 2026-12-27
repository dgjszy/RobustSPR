import SPR.N9.TripleLine.Proper

/-!
# Scale of the proper column

The unit of normalization is the third coefficient of the interpolant.
The weak quartic need not itself be monic.
-/
namespace SPR.N9.TripleLine
noncomputable section
open Polynomial SPR.General.RadiusBound FourValues Shift

def square (a : Fin 3 → ℝ) := nodeProduct a ^ 2

theorem square_deg (a : Fin 3 → ℝ) : (square a).natDegree = 6 := by
  rw [square,natDegree_pow,nodeProduct_degree,Fintype.card_fin]

theorem square_top (a : Fin 3 → ℝ) : (square a).coeff 6 = 1 := by
  have h := ((nodeProduct_monic a).pow 2).coeff_natDegree
  change (square a).coeff (square a).natDegree = 1 at h
  rw [square_deg] at h
  exact h

/-- A proper rational column with a positive multiple of the prescribed square. -/
structure Column (X₀ V : ℝ[X]) (a : Fin 3 → ℝ) where
  P : ℝ[X]
  B : ℝ[X]
  σ : ℝ
  pd : P.natDegree ≤ 3
  bd : B.natDegree ≤ 2
  lead : P.coeff 3 = 1
  pos : 0 < σ
  eq : P * V + B * X₀ = C σ * square a

variable {z : Fin 4 → ℝ} {a : Fin 3 → ℝ} {X₀ V : ℝ[X]} {α : ℝ}

theorem column (hx : X₀ = C α * nodeProduct z) (hα : 0 < α)
    (hv : V.natDegree ≤ 3) (hz : Function.Injective z) (hw : ∀ i, 0 < weight z V i)
    (ha : ∀ i, (nodeProduct a).eval (z i) ≠ 0) :
    Nonempty (Column X₀ V a) := by
  let U := initial z a V
  have hp : 0 < U.coeff 3 := initial_pos z a V hw ha
  have hu : U.natDegree ≤ 3 := initial_deg z a V
  obtain ⟨Q,hQ⟩ := initial_eq z a V hz hw
  change square a - U*V = nodeProduct z * Q at hQ
  have hd : Q.natDegree ≤ 2 := by
    apply Ratio.quotient_degree _ hQ
    exact (natDegree_sub_le _ _).trans (max_le (square_deg a).le
      (natDegree_mul_le.trans (show U.natDegree + V.natDegree ≤ 3+3 from Nat.add_le_add hu hv)))
  let k := (U.coeff 3)⁻¹
  refine ⟨⟨C k*U,C k*(C α⁻¹*Q),k,(natDegree_C_mul_le _ _).trans hu,
    (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hd),?_,inv_pos.mpr hp,?_⟩⟩
  · rw [coeff_C_mul]
    exact inv_mul_cancel₀ hp.ne'
  · have ha' : C α⁻¹ * C α = (1 : ℝ[X]) := by
      rw [← C_mul,inv_mul_cancel₀ hα.ne',map_one]
    rw [hx]
    linear_combination C k * (Q * nodeProduct z) * ha' - C k * hQ

end
end SPR.N9.TripleLine
