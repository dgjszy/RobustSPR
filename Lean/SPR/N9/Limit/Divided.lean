import SPR.N9.Limit.Inner

/-!
# The limiting lower contact after exact division, including zero
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Sample

variable (s : Sample K)

abbrev g := (edge s.J false false).divX

theorem lower_cost {i : Fin 10} (h : choice false (s.d.cell i) = false) :
    (evenAxis s.weak).eval (s.t i) * s.g.eval (s.t i) +
      (oddAxis s.weak).eval (s.t i) *
        (edge s.J true (choice true (s.d.cell i))).eval (s.t i) < 0 := by
  have hz := s.R.face_zero (s.live i) false
  rw [h] at hz
  have he := X_mul_divX_add (edge s.J false false)
  have hh := congrArg (eval (s.t i)) he
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at hh
  have hp : 0 < (evenAxis s.weak).eval (s.t i) := by
    have H := s.R.block_sign (s.live i) false
    rw [h] at H
    exact H
  have h₀ := mul_pos hp (edge_zero s.R.ref.stable false false)
  apply neg_of_mul_neg_right _ (s.tp i).le
  change (block s.weak false * edge s.J false false +
    block s.weak true * edge s.J true (choice true (s.d.cell i))).eval (s.t i) = 0 at hz
  simp only [eval_add,block,eval_mul,eval_X,Bool.false_eq_true,if_false,if_true,← hh] at hz
  unfold g
  linarith only [h₀,hz]

end Sample

namespace Run

variable (u : Run K b)

def lower (v : Bool) := u.P false * u.G + u.P true * u.A true v

theorem lower_factor (v : Bool) : u.S false v = X * u.lower v := by
  rw [S,spectrum,u.fact,lower]
  simp only [P,axial,if_true,Bool.false_eq_true,if_false]
  ring

theorem lower_nonneg (v : Bool) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (u.lower v).eval x := by
  apply Ratio.extend_nonneg _ _ x hx
  intro t ht
  have h := u.nonneg_S false v t ht.le
  rw [u.lower_factor,eval_mul,eval_X] at h
  exact nonneg_of_mul_nonneg_right h ht

theorem tend_G (i : Fin 10) :
    Tendsto (fun j ↦ (u.s j).g.eval ((u.s j).t i)) atTop (𝓝 (u.G.eval (u.t i))) := by
  have hd (j : ℕ) : (u.s j).g.natDegree < 4 := by
    rw [Sample.g,natDegree_divX_eq_natDegree_tsub_one,edge_degree (u.s j).R.ref.stable]
    decide
  simp_rw [eval_eq_sum_range' (hd _),
    eval_eq_sum_range' (u.g_degree.trans_lt (by decide : 3 < 4))]
  apply tendsto_finsetSum
  intro m _
  simp only [Sample.g,Sample.ends,G,lower_end,coeff_divX,taylor_coeff]
  exact ((hasseDeriv (m+1) (edge K false false)).continuous.continuousAt.tendsto.comp
    u.tend_c).mul ((u.tend_t i).pow m)

/-- The extra constant in each approximant has the right sign to keep
the divided limit nonpositive, even when the node itself goes to zero. -/
theorem lower_tight {i : Fin 10} (h : choice false (u.d.cell i) = false) :
    (u.lower (choice true (u.d.cell i))).eval (u.t i) = 0 := by
  apply le_antisymm _ (u.lower_nonneg _ _ (u.nonneg i))
  rw [lower,eval_add,eval_mul,eval_mul]
  have hh := ((u.tend_P (u.tend_t i) false).mul (u.tend_G i)).add
    ((u.tend_P (u.tend_t i) true).mul (u.tend_chosen (u.tend_t i) i true))
  apply le_of_tendsto hh
  exact Eventually.of_forall fun j ↦ ((u.s j).lower_cost (i := i) (by rwa [u.repeats])).le

end Run

end
end SPR.N9.Limit

