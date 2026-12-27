import SPR.N8.Recovery.Quadrature

/-!
# Rigidity on a compact track

The first eight limiting positions are always finite. They force
the degree-seven determinant to vanish identically when all rows
are weak. This includes a ninth row at infinity.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {u : Run K}

theorem top_nonneg (u : Run K) : 0 ≤ u.top := by
  have h (i : ℕ) : 0 ≤ (u.s i).weak.coeff 8 := by
    have ht := u.live_top i
    norm_num [coeff_evenAxis] at ht
    exact ht.le
  exact ge_of_tendsto (u.tend_coeff 8) (Filter.Eventually.of_forall h)

namespace Track

variable (g : u.Track)

theorem finite_eval {j : Fin 9} (hj : g.z j < 1)
    {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3)
    (h : ∀ j, 0 ≤ g.read U V j) :
    (u.P * V - u.Q * U).eval (g.x j) = 0 := by
  have ht := g.tight hU hV h j
  rw [g.read_eq hU hV] at ht
  have he := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero_iff.mp (g.sign j).ne').2
  have hx := g.nonneg hj
  rw [← g.inverse hj,compactScalarEval_at_physical (Grid.budget hU hV) hx] at he
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

theorem unique_axes {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3)
    (h : ∀ j, 0 ≤ g.read U V j) :
    ∃ c : ℝ, U = u.P * C c ∧ V = u.Q * C c := by
  let y (i : Fin 8) := g.x i.castSucc
  have hf (i : Fin 8) := g.finite (show i.castSucc ≠ 8 by fin_cases i <;> decide)
  have hy : Function.Injective y := by
    intro i j he
    unfold y at he
    have hh := g.inverse (hf i)
    rw [he,g.inverse (hf j)] at hh
    exact Fin.castSucc_injective _ (g.strict.injective hh.symm)
  apply proportional hV
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hy
    (fun i ↦ g.finite_eval (hf i) hU hV h) ?_
  rw [Fintype.card_fin]
  exact (Grid.budget (u := u) hU hV).trans_lt (by decide)

/-- A competing weak numerator cannot change any relative coefficient. -/
theorem unique_polynomial {f : ℝ[X]} (hd : f.natDegree ≤ 8)
    (h : ∀ j, 0 ≤ g.read (evenAxis f) (oddAxis f) j) :
    ∃ c : ℝ, f = numeratorPoly u.b * C c := by
  obtain ⟨c,he,ho⟩ := g.unique_axes (evenAxis_degree_le hd) (oddAxis_degree_le hd) h
  refine ⟨c,?_⟩
  have h₁ := assemble_axes f
  have h₂ := assemble_axes (numeratorPoly u.b)
  rw [he,ho,P,Q] at h₁
  rw [← h₂,← h₁]
  simp only [assemble,mul_comp,C_comp,map_mul,expand_C]
  ring

end Track
end
end SPR.N8.Shift.Run
