import SPR.N9.BothValues.Reduce
import SPR.N9.ThreeMoves.Barrier

/-!
# Two independent lower bounds from coefficients of the translated widths
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


private theorem coefficients {p : ℝ[X]} {a b c d h : ℝ}
    (he : ∀ t : ℝ, p.eval t = h*((t-a)*(t-b)*(t-c)*(t-d))) :
    p.coeff 3 = -h*(a+b+c+d) ∧
    p.coeff 1 = -h*(a*b*c+a*b*d+a*c*d+b*c*d) := by
  have eq : p = Polynomial.C h *
      (X^4 - Polynomial.C (a+b+c+d)*X^3 +
      Polynomial.C (a*b+a*c+a*d+b*c+b*d+c*d)*X^2 -
      Polynomial.C (a*b*c+a*b*d+a*c*d+b*c*d)*X + Polynomial.C (a*b*c*d)) := by
    apply Polynomial.funext
    intro t
    simp only [he,eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_sub]
    ring
  rw [eq]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num
  constructor <;> ring

private theorem wide (e : Bool) :
    SPR.N8.Middle.Width (taylor C.zero (C.D.W e)) :=
  Origin.moved_width C.pos
    ⟨natDegree_sub_le_of_le (C.ok.deg _ _) (C.ok.deg _ _),C.ok.widths _,C.ok.pos _⟩

theorem third :
    C.lead true true*(C.ρ+C.π+C.γ+C.δ) ≤
      C.lead true false*(C.α+C.i+C.Y+C.O) := by
  have h := (wide C true).coeff 3
  rw [Shift.Data.W,map_sub,coeff_sub] at h
  change 0 ≤ (C.F true).coeff 3 - (C.F false).coeff 3 at h
  rw [(coefficients C.Fplus).1,(coefficients C.Fminus).1] at h
  linarith only [h]

theorem first :
    C.lead false true*(C.η*C.k*C.n) < C.lead false false*(C.ξ*C.K*C.N) := by
  have h := (wide C false).coeff 1
  rw [Shift.Data.W,map_sub,coeff_sub] at h
  change 0 ≤ (C.H true).coeff 1 - (C.H false).coeff 1 at h
  have h₀ : ∀ t, (C.H false).eval t =
      C.lead false false*((t-0)*(t-C.ξ)*(t-C.K)*(t-C.N)) := by
    intro t
    rw [C.Hplus,sub_zero]
  rw [(coefficients C.Hminus).2,(coefficients h₀).2] at h
  have hk := C.zero_v.trans (C.vd.trans (C.dx.trans C.xk))
  have hn := hk.trans C.kn
  have he := C.zero_η
  have hw := C.origin
  have ha := C.lead_pos false true
  linarith only [h,show 0 < C.lead false true * C.ω *
    (C.η*C.k+C.η*C.n+C.k*C.n) by positivity]

end
end SPR.N9.BothValues
