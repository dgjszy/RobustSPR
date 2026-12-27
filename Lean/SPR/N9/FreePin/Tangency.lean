import SPR.N9.FreePin.Derivative

/-!
# Remove both weak blocks from the derivative restriction
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def reduced (W : ℝ[X]) :=
  W*(C.F true - C.F false) - C.F false * C.F true * (C.H true-C.H false)

theorem corner (i j : Bool) :
    C.sheet i j = C.Vw*C.H i + C.Xw*C.F j := by
  apply Polynomial.funext
  intro t
  simp only [sheet,Vw,Xw,H,F,taylor_eval,Data.Q,eval_add,eval_mul]

theorem remove (W : ℝ[X]) :
    C.testPoly W = (C.H true*C.F true+W)*C.sheet false false + C.Xw*C.reduced W := by
  simp only [testPoly,reduced,C.corner]
  ring

theorem at_four : (C.sheet false false).eval C.u = 0 := by
  rw [sheet,taylor_eval,u,sub_add_cancel]
  exact C.four.zero _ _ (by decide) (by decide)

theorem flat : (C.sheet false false).derivative.eval C.u = 0 := by
  have h : IsLocalMin (fun t => (C.sheet false false).eval t) C.u := by
    have hu : 0 < C.u + C.toFrame.zero := by simpa [u] using C.four.pos
    filter_upwards [Ioi_mem_nhds (show -C.toFrame.zero < C.u by linarith only [hu])]
      with t ht
    rw [C.at_four,sheet,taylor_eval]
    exact (C.ok.sheet _ _).nonneg _ (by change -C.toFrame.zero < t at ht; linarith)
  exact h.hasDerivAt_eq_zero ((C.sheet false false).hasDerivAt _)

/-- Even if the fourth-cell minimum has higher multiplicity, its first derivative vanishes. -/
theorem slope {W : ℝ[X]} (h : C.Tests W) (hp : C.π < C.u)
    (he : (C.reduced W).eval C.u = 0) :
    0 ≤ (C.reduced W).derivative.eval C.u := by
  have hu : 0 < C.Xw.eval C.u := by
    rw [Xw,taylor_eval,u,sub_add_cancel]
    exact C.four.sign true
  have ht : (C.testPoly W).eval C.u = 0 := by
    rw [C.remove,eval_add,eval_mul,eval_mul,C.at_four,he,mul_zero,mul_zero,zero_add]
  have hd := C.derivative_test h hp ht
  rw [C.remove,map_add,derivative_mul,derivative_mul] at hd
  simp only [eval_add,eval_mul,C.at_four,C.flat,he,mul_zero,zero_add] at hd
  exact nonneg_of_mul_nonneg_right hd hu

end
end SPR.N9.FreePin.Layout
