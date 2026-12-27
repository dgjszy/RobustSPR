import SPR.N9.Limit.Select

/-!
# Coefficient limits and moving evaluations of both real axes
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

abbrev α := start u.base
abbrev weak := numeratorPoly u.f
abbrev P (e : Bool) := axial e u.weak
abbrev A (e v : Bool) := axisEnd K u.α u.r e v
abbrev G := (taylor u.α (edge K false false)).divX

theorem ap : 0 < u.α := start_pos u.base
theorem weak_degree : u.weak.natDegree ≤ 9 := natDegree_numeratorPoly_le _
theorem weak_ne : u.weak ≠ 0 := by
  intro he
  have hx : u.f = 0 := by
    funext k
    exact (coeff_numeratorPoly u.f k).symm.trans (by
      rw [show numeratorPoly u.f = 0 from he,coeff_zero]
      rfl)
  simpa [hx] using u.unit

theorem degree (e : Bool) : (u.P e).natDegree ≤ 4 := by
  cases e
  · exact evenAxis_degree_le u.weak_degree
  exact oddAxis_degree_le u.weak_degree

theorem axis_degree (e v : Bool) : (u.A e v).natDegree ≤ 4 :=
  end_degree u.base.stable _ _ _ _

theorem coeff (j : ℕ) :
    Tendsto (fun i ↦ (u.s i).weak.coeff j) atTop (𝓝 (u.weak.coeff j)) := by
  by_cases hj : j < 10
  · let k : Fin (9+1) := ⟨j,hj⟩
    have h (w : RowSpace 9) : (numeratorPoly w).coeff j = w k := coeff_numeratorPoly w k
    simp only [Sample.weak,weak,h]
    exact tendsto_pi_nhds.mp u.tend_f k
  have h (w : RowSpace 9) : (numeratorPoly w).coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_numeratorPoly_le _).trans_lt (by omega))
  simp only [Sample.weak,weak,h]
  exact tendsto_const_nhds

variable {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t))

include hx

theorem tend_P (e : Bool) :
    Tendsto (fun j ↦ (axial e (u.s j).weak).eval (x j)) atTop (𝓝 ((u.P e).eval t)) := by
  have hd (j : ℕ) : (axial e (u.s j).weak).natDegree < 5 := by
    cases e
    · exact (evenAxis_degree_le (u.s j).R.ref.degree).trans_lt (by decide)
    exact (oddAxis_degree_le (u.s j).R.ref.degree).trans_lt (by decide)
  simp_rw [eval_eq_sum_range' (hd _),eval_eq_sum_range' ((u.degree e).trans_lt (by decide : 4 < 5))]
  apply tendsto_finsetSum
  intro i _
  simp only [P,axial_coeff]
  exact (tendsto_const_nhds.mul (u.coeff _)).mul (hx.pow i)

theorem tend_A (e v : Bool) :
    Tendsto (fun j ↦ (edge (u.s j).J e v).eval (x j)) atTop (𝓝 ((u.A e v).eval t)) := by
  have he (p : ℝ[X]) :
      Tendsto (fun j ↦ p.eval (x j+(u.s j).c)) atTop (𝓝 (p.eval (t+u.α))) :=
    p.continuous.continuousAt.tendsto.comp (hx.add u.tend_c)
  cases v
  · simp only [Sample.ends,A,lower_end,taylor_eval]
    exact he _
  simp only [Sample.ends,A,upper_end,eval_add,eval_mul,eval_C,taylor_eval]
  cases e
  · exact (he _).add (u.tend_r.mul (he _))
  exact (he _).add (tendsto_const_nhds.mul (he _))

theorem tend_chosen (i : Fin 10) (e : Bool) :
    Tendsto (fun j ↦ (edge (u.s j).J e (choice e ((u.s j).d.cell i))).eval (x j))
      atTop (𝓝 ((u.A e (choice e (u.d.cell i))).eval t)) := by
  simp_rw [u.repeats]
  exact u.tend_A hx e _

end Run

end
end SPR.N9.Limit

