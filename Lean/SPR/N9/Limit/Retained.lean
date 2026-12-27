import SPR.N9.Limit.Convergence
import SPR.N9.Limit.Test

/-!
# A positive limiting fraction from only the ten limiting nodes
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

theorem fact : u.A false false = X * u.G := by
  have hh := X_mul_divX_add (taylor u.α (edge K false false))
  have hz : (edge K false false).eval u.α = 0 := root_eval u.base.stable false false 0
  rw [taylor_coeff_zero,hz,C_0,add_zero] at hh
  rw [A,lower_end]
  exact hh.symm

theorem g_degree : u.G.natDegree ≤ 3 := by
  rw [G,natDegree_divX_eq_natDegree_tsub_one,natDegree_taylor,
    edge_degree u.base.stable]

theorem odd_at_lower {x : ℝ} (he : (u.A false false).eval x = 0) (v : Bool) :
    0 < (u.A true false).eval x * (u.A true v).eval x := by
  rw [A,lower_end,taylor_eval,root_value u.base.stable] at he
  have hz := (mul_eq_zero.mp he).resolve_left (edge_lead u.base.stable _ _).ne'
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [A,A,odd_full,odd_full,taylor_eval,taylor_eval,sub_eq_zero.mp hi]
  have h₁ := cross_sign u.base.stable false false false i
  have h₂ := cross_sign u.base.stable false false v i
  have h := h₁.mul h₂
  simpa [Signed] using h

theorem no_test {G M : ℝ[X]} (hG : G.natDegree ≤ 3) (hM : M.natDegree ≤ 4)
    (hp : ∀ i : Fin 10, 0 <
      G.eval (u.t i) * (u.A false (choice false (u.d.cell i))).eval (u.t i) +
      M.eval (u.t i) * (u.A true (choice true (u.d.cell i))).eval (u.t i)) : False := by
  have h : ∀ᶠ j in atTop, ∀ i : Fin 10, 0 <
      G.eval ((u.s j).t i) *
        (edge (u.s j).J false (choice false ((u.s j).d.cell i))).eval ((u.s j).t i) +
      M.eval ((u.s j).t i) *
        (edge (u.s j).J true (choice true ((u.s j).d.cell i))).eval ((u.s j).t i) := by
    rw [eventually_all]
    intro i
    have he (P : ℝ[X]) :
        Tendsto (fun j ↦ P.eval ((u.s j).t i)) atTop (𝓝 (P.eval (u.t i))) :=
      P.continuous.continuousAt.tendsto.comp (u.tend_t i)
    exact (((he G).mul (u.tend_chosen (u.tend_t i) i false)).add
      ((he M).mul (u.tend_chosen (u.tend_t i) i true))).eventually (lt_mem_nhds (hp i))
  obtain ⟨j,hj⟩ := h.exists
  exact (u.s j).forbid hG hM hj

/-- No compact uniform perturbation estimate is required. A single
strict reading at each of these ten finite limits is already impossible. -/
theorem retained : 0 < u.r := by
  apply lt_of_le_of_ne u.hr.1
  intro hz
  have he (v : Bool) : u.A false v = X * u.G := by
    rw [← u.fact]
    cases v <;> simp [A,axisEnd,← hz]
  let M := u.A true false
  have hv : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin 10, 0 <
      u.G.eval (u.t i) * (u.A false (choice false (u.d.cell i))).eval (u.t i) +
      (C ε * M).eval (u.t i) * (u.A true (choice true (u.d.cell i))).eval (u.t i) := by
    rw [eventually_all]
    intro i
    let t := u.t i
    let v := choice true (u.d.cell i)
    have ht := u.nonneg i
    simp only [he,eval_mul,eval_X,eval_C]
    by_cases ha : u.t i * u.G.eval (u.t i) = 0
    · have hb := u.odd_at_lower (x := t) (by rw [u.fact,eval_mul,eval_X]; exact ha) v
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [ha,mul_zero,zero_add,mul_assoc]
      exact mul_pos hε hb
    have hb : 0 < u.G.eval t * (t * u.G.eval t) := by
      rw [mul_left_comm]
      exact mul_pos (lt_of_le_of_ne ht (left_ne_zero_of_mul ha).symm)
        (mul_self_pos.mpr (right_ne_zero_of_mul ha))
    have hh : Continuous (fun ε : ℝ ↦ u.G.eval t * (t * u.G.eval t) +
        ε * M.eval t * (u.A true v).eval t) := by fun_prop
    exact (hh.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (by simp only [zero_mul,add_zero]; exact hb)))
  obtain ⟨ε,hε⟩ := hv.exists
  exact u.no_test u.g_degree ((natDegree_C_mul_le ..).trans (u.axis_degree true false)) hε

end Run

end
end SPR.N9.Limit

