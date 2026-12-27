import SPR.N9.LastSeven.Products

/-!
# Unscaled axes and two amplitudes
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

abbrev Xw := M.D.P false
abbrev Cw := M.D.P true
abbrev F (v : Bool) := M.D.A false v
abbrev H (v : Bool) := M.D.A true v
abbrev E := M.D.W false
abbrev Dₒ := M.D.W true
abbrev κ := M.Xw.coeff 4 * (M.F false).coeff 4
abbrev μ := M.Xw.coeff 4 * (M.F true).coeff 4
abbrev σ := M.Cw.coeff 4

theorem kp : 0 < M.κ := mul_pos (M.lead false) (M.top false false)
theorem mp : 0 < M.μ := mul_pos (M.lead false) (M.top false true)
theorem sp : 0 < M.σ := M.lead true

theorem weakX (t : ℝ) : M.Xw.eval t = M.Xw.coeff 4 *
    ((t-M.r)*(t-M.s)*(t-M.h)*(t-M.l)) := M.weak_eval false t

theorem weakC (t : ℝ) : M.Cw.eval t = M.σ *
    ((t-M.c)*(t-M.d)*(t-M.j)*(t-M.z)) := M.weak_eval true t

theorem H_low (t : ℝ) : (M.H false).eval t =
    (t-M.η)*(t-M.B)*(t-M.L)*(t-M.o) := by
  simpa only [M.monic,one_mul] using M.edge_eval true false t

theorem H_high (t : ℝ) : (M.H true).eval t =
    (t-M.ξ)*(t-M.A)*(t-M.N)*(t-M.W) := by
  simpa only [M.monic,one_mul] using M.edge_eval true true t

theorem F_high (t : ℝ) : (M.F true).eval t = (M.F true).coeff 4 *
    ((t-M.ρ)*(t-M.π)*(t-M.γ)*(t-M.δ)) := M.edge_eval false true t

def reduced (e : Bool) := M.Xw*M.G + M.Cw*M.H e

theorem lowerEval (e : Bool) (t : ℝ) :
    (M.reduced e).eval t =
      M.κ*((t-M.r)*(t-M.s)*(t-M.h)*(t-M.l))*((t-M.i)*(t-M.k)*(t-M.n)) +
      M.Cw.eval t * (M.H e).eval t := by
  rw [reduced,eval_add,eval_mul,eval_mul,M.weakX,M.G_eval]
  unfold κ F
  ring

theorem reducedZero : (M.reduced false).eval M.a = 0 := M.lower 0 rfl

theorem both (t : ℝ) : (M.D.Q true false).eval t =
    M.μ*((t-M.r)*(t-M.s)*(t-M.h)*(t-M.l))*((t-M.ρ)*(t-M.π)*(t-M.γ)*(t-M.δ)) +
    t*M.Cw.eval t*(M.H false).eval t := by
  change (M.Xw*M.F true + X*M.Cw*M.H false).eval t = _
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X,M.weakX,M.F_high]
  unfold μ
  ring

end
end SPR.N9.LastSeven.Face
