import SPR.N9.LastSeven.Order

/-!
# The six quartics and their actual leading coefficients
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

theorem axis (e u : Bool) : StrictMono (M.D.z e u) := by
  intro i j hij
  apply M.bands
  unfold level
  omega

theorem roots (e : Bool) : StrictMono (fun i ↦ M.D.w (level e i)) := by
  intro i j hij
  apply M.wm <;> unfold level <;> cases e <;> simp <;> omega

theorem edge_eval (e u : Bool) (t : ℝ) :
    (M.D.A e u).eval t = (M.D.A e u).coeff 4 *
      ((t-M.D.z e u 0)*(t-M.D.z e u 1)*(t-M.D.z e u 2)*(t-M.D.z e u 3)) := by
  have he := congrArg (eval t) (Shift.factor (M.axis e u).injective (M.edge e u) (M.root e u))
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

theorem weak_eval (e : Bool) (t : ℝ) :
    (M.D.P e).eval t = (M.D.P e).coeff 4 *
      ((t-M.D.w (level e 0))*(t-M.D.w (level e 1))*
        (t-M.D.w (level e 2))*(t-M.D.w (level e 3))) := by
  have he := congrArg (eval t) (Shift.factor (M.roots e).injective (M.deg e) (M.weak e))
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

theorem G_eval (t : ℝ) :
    M.G.eval t = (M.D.A false false).coeff 4 * ((t-M.i)*(t-M.k)*(t-M.n)) := by
  suffices h : M.G = Polynomial.C ((M.D.A false false).coeff 4) *
      ((X-Polynomial.C M.i)*(X-Polynomial.C M.k)*(X-Polynomial.C M.n)) by
    simp [h]
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  rw [← M.low]
  apply Polynomial.funext
  intro x
  rw [M.edge_eval,M.z0]
  simp only [eval_mul,eval_C,eval_sub,eval_X,sub_zero]
  unfold i k n
  ring

end
end SPR.N9.LastSeven.Face
