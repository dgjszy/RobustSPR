import SPR.N8.Boundary.LimitAxes

/-!
# Convergence of the physical weak axes and the four endpoints

All convergence statements allow a moving finite argument. The physical
coordinate is shifted only on the denominator side. Each weak numerator
belongs to the coordinates of its own shifted box.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

theorem tend_coeff (j : ℕ) :
    Tendsto (fun i ↦ (u.s i).weak.coeff j) atTop (𝓝 ((numeratorPoly u.b).coeff j)) := by
  by_cases hj : j < 9
  · let k : Fin (8+1) := ⟨j, hj⟩
    have hc (b : RowSpace 8) : (numeratorPoly b).coeff j = b k := coeff_numeratorPoly b k
    simp only [Layer.weak, hc]
    exact tendsto_pi_nhds.mp u.tend_b k
  · have hc (b : RowSpace 8) : (numeratorPoly b).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_numeratorPoly_le _).trans_lt (by omega))
    simp only [Layer.weak, hc]
    exact tendsto_const_nhds

variable {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t))

include hx

theorem tend_even :
    Tendsto (fun i ↦ (evenAxis (u.s i).weak).eval (x i)) atTop (𝓝 (u.P.eval t)) := by
  simp only [P, eval_evenAxis_eight (natDegree_numeratorPoly_le _)]
  exact ((((u.tend_coeff 0).sub ((u.tend_coeff 2).mul hx)).add
    ((u.tend_coeff 4).mul (hx.pow 2))).sub ((u.tend_coeff 6).mul (hx.pow 3))).add
      ((u.tend_coeff 8).mul (hx.pow 4))

theorem tend_odd :
    Tendsto (fun i ↦ (oddAxis (u.s i).weak).eval (x i)) atTop (𝓝 (u.Q.eval t)) := by
  simp only [Q, eval_oddAxis_eight (natDegree_numeratorPoly_le _)]
  exact (((u.tend_coeff 1).sub ((u.tend_coeff 3).mul hx)).add
    ((u.tend_coeff 5).mul (hx.pow 2))).sub ((u.tend_coeff 7).mul (hx.pow 3))

theorem tend_translate (p : ℝ[X]) :
    Tendsto (fun i ↦ (taylor (u.s i).c p).eval (x i)) atTop
      (𝓝 ((taylor u.α p).eval t)) := by
  simp only [taylor_eval]
  exact (p.continuous.continuousAt.tendsto).comp (hx.add u.tend_c)

theorem tend_lower :
    Tendsto (fun i ↦ (evenEnd (u.s i).source false).eval (x i)) atTop (𝓝 (u.A.eval t)) := by
  simp only [A, Layer.even_end, even_lower]
  exact u.tend_translate hx _

theorem tend_upper :
    Tendsto (fun i ↦ (evenEnd (u.s i).source true).eval (x i)) atTop (𝓝 (u.F.eval t)) := by
  simp only [F, Layer.even_end, even_upper, eval_add, eval_mul, eval_C]
  exact (u.tend_translate hx _).add (u.tend_r.mul (u.tend_translate hx _))

theorem tend_end (v : Bool) :
    Tendsto (fun i ↦ (oddEnd (u.s i).source v).eval (x i)) atTop (𝓝 ((u.H v).eval t)) := by
  simp only [H, Layer.odd_end, odd]
  exact u.tend_translate hx _

omit hx in
/-- The lower fourth root remains bounded, even for arbitrary changes
of witness between neighboring layers. -/
theorem last_bounded :
    ∃ M : ℝ, ∀ i, 0 ≤ (u.s i).lastRoot ∧ (u.s i).lastRoot ≤ M := by
  classical
  let P := evenEnd K false
  have hn : P ≠ 0 := by
    intro h
    have ht : P.coeff 4 = 1 := evenEnd_top K false
    simp [h] at ht
  obtain ⟨M,hM⟩ := P.roots.toFinset.finite_toSet.bddAbove
  refine ⟨M, fun i ↦ ⟨(bandPoint_pos (u.s i).witness.stable 6 false).le, ?_⟩⟩
  have hz : (evenEnd (u.s i).source false).eval (u.s i).lastRoot = 0 :=
    bandEnd_root (u.s i).witness.stable 6 false
  rw [Layer.even_end, even_lower, taylor_eval] at hz
  have hm : (u.s i).lastRoot + (u.s i).c ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)
  exact (le_add_of_nonneg_right (u.s i).hc).trans (hM hm)

end
end SPR.N8.Shift.Run
