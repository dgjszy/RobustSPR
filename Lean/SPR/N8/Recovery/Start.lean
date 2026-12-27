import SPR.N8.Recovery.Core
import SPR.N8.Recovery.Rows

/-!
# Recovery of the divided contact at the physical origin

The constant of the moving lower endpoint is positive. At a first
contact tending to zero we can discard its contribution with the
correct inequality sign. Nonnegativity on the limiting closed half-axis
then gives equality for the divided spectrum.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

theorem tend_quotient {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun i ↦ (evenEnd (u.s i).source false).divX.eval (x i)) atTop
      (𝓝 ((quotient u.base.stable).eval t)) := by
  have hc : Continuous (fun z : ℝ × ℝ ↦
      (taylor z.1 (evenEnd K false)).divX.eval z.2) := by
    have hd (z : ℝ) : (taylor z (evenEnd K false)).divX.natDegree < 4 := by
      rw [natDegree_divX_eq_natDegree_tsub_one,natDegree_taylor]
      have h := (end_degree K false).1
      omega
    simp only [eval_eq_sum_range' (hd _),coeff_divX,taylor_coeff]
    fun_prop
  simp only [Layer.even_end,even_lower,quotient]
  have h := hc.continuousAt.tendsto.comp (u.tend_c.prodMk_nhds hx)
  exact h

theorem strip_constant {t A B H : ℝ} {E : ℝ[X]} (ht : 0 < t)
    (hp : 0 ≤ A) (he : 0 ≤ E.eval 0) (hz : A * E.eval t + t * B * H = 0) :
    A * E.divX.eval t + B * H ≤ 0 := by
  have hm := congrArg (Polynomial.eval t) (X_mul_divX_add E)
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at hm
  apply nonpos_of_mul_nonpos_right _ ht
  rw [← hm] at hz
  linarith only [hz,mul_nonneg hp he]

/-- This is the nontrivial zero condition. Evaluation of the undivided
quartic pairing alone would impose no constraint at this endpoint. -/
theorem first_zero (he : u.sideE 0 = false)
    (hx : Tendsto (fun n ↦ u.point n 0) atTop (𝓝 0)) :
    (u.lowerSpectrum (u.sideH 0)).eval 0 = 0 ∧ 0 < u.P.eval 0 := by
  have hH := u.tend_end hx (u.sideH 0)
  have hz : (u.lowerSpectrum (u.sideH 0)).eval 0 = 0 := by
    apply le_antisymm _ (u.lower_nonneg _ le_rfl)
    rw [lowerSpectrum,eval_add,eval_mul,eval_mul]
    apply le_of_tendsto (((u.tend_even hx).mul (u.tend_quotient hx)).add
      ((u.tend_odd hx).mul hH))
    filter_upwards [hH.eventually (lt_mem_nhds (u.odd_zero _))] with i hi
    have ha := u.height_sign i 0
    norm_num at ha
    have hp : 0 < (evenAxis (u.s i).weak).eval (u.point i 0) := by
      change 0 < (oddEnd (u.s i).source (u.sideH 0)).eval (u.point i 0) at hi
      rw [(u.readings i 0).2] at hi
      exact pos_of_mul_pos_left hi ha.le
    have hc := u.contact i 0
    dsimp only at hc
    rw [he] at hc
    exact strip_constant (u.point_pos i 0) hp.le
      (evenEnd_at_zero_pos (u.s i).witness.stable false).le hc
  refine ⟨hz,lt_of_le_of_ne u.even_constant ?_⟩
  intro hn
  rw [lowerSpectrum,eval_add,eval_mul,eval_mul,← hn,zero_mul,zero_add] at hz
  exact (mul_pos u.Q_zero (u.odd_zero _)).ne' hz

end
end SPR.N8.Shift.Run
