import SPR.N9.FreeRows.Names

/-!
# Preserve actual amplitudes and both leading ratios
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def even (b : Bool) (t : ℝ) := if b then (t - V.ρ) * (t - V.π) * (t - V.γ) * (t - V.δ)
  else (t - V.α) * (t - V.i) * (t - V.Y) * (t - V.O)
def other (b : Bool) (t : ℝ) := if b then (t - V.ω) * (t - V.η) * (t - V.k) * (t - V.n)
  else (t + V.τ) * (t - V.ξ) * (t - V.A) * (t - V.N)
def weak (t : ℝ) := (t - V.r) * (t - V.s) * (t - V.h) * (t - V.l)
def three (t : ℝ) := (t - V.c) * (t - V.d) * (t - V.j)

theorem distance (t a : ℝ) : V.coord t - V.coord a = V.unit * (t - a) := by
  unfold coord
  ring

theorem first (t : ℝ) : V.coord t + V.τ = V.unit * t := by
  unfold coord τ
  ring

theorem weak_eq (t : ℝ) :
    V.C.hi * V.weak (V.coord t) = V.unit ^ 4 * V.C.Xw.eval t := by
  rw [V.C.toFrame.high]
  unfold weak r s h l
  simp only [distance]
  ring

theorem three_eq (t : ℝ) :
    V.C.lo * V.three (V.coord t) = V.unit ^ 3 * V.C.Vw.eval t := by
  rw [V.C.toFrame.low]
  unfold three c d j
  simp only [distance]
  ring

theorem even_eq (b : Bool) (t : ℝ) :
    V.C.lead true b * V.even b (V.coord t) = V.unit ^ 4 * (V.C.F b).eval t := by
  cases b
  · have h : (V.C.F false).eval t =
        V.C.lead true false * ((t - V.C.α) * (t - V.C.i) * (t - V.C.Y) * (t - V.C.O)) := by
      rw [F,taylor_eval,V.C.ok.edge_eval]
      unfold Frame.α Frame.i Frame.Y Frame.O lead
      ring
    rw [h]
    simp only [even,Bool.false_eq_true,if_false,α,i,Y,O,distance]
    ring
  · rw [V.C.Fplus]
    simp only [even,if_true,ρ,π,γ,δ,distance]
    ring

theorem other_eq (b : Bool) (t : ℝ) :
    V.C.lead false b * V.other b (V.coord t) = V.unit ^ 4 * (V.C.H b).eval t := by
  cases b
  · rw [V.C.Hplus]
    simp only [other,Bool.false_eq_true,if_false,ξ,A,N,distance,first]
    ring
  · rw [V.C.Hminus]
    simp only [other,if_true,ω,η,k,n,distance]
    ring


end SPR.N9.FreeRate.View
end
