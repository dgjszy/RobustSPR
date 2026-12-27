import SPR.N9.TripleLine.Unique

/-!
# Straightening all remaining contact quotients

The normalized basis is fixed by the three original contacts. At every
other site the transformed true quotient takes a value on one line.
Even if the original contact is flatter than quadratic, its transformed
derivative equals the slope of this same line.
-/
namespace SPR.N9.TripleLine.Column
noncomputable section
open Polynomial SPR.General.RadiusBound

variable {a : Fin 3 → ℝ} {X₀ V H F : ℝ[X]} (M : Column X₀ V a)

theorem canonical (hx : X₀.natDegree ≤ 4) (hv : V.natDegree ≤ 3)
    (hi : Function.Injective a) (hn : ∀ i, X₀.eval (a i) ≠ 0)
    (hh : ∀ i, H.eval (a i) ≠ 0) (hs : square a ∣ X₀ * F + V * H) :
    Basis a F H M.P M.B M.topRight M.bottomRight := by
  refine ⟨M.pd,M.bd,M.top_degree hx,M.bottom_degree hv,M.lead,
    M.bottom_lead hx hv,?_,?_,M.determinant⟩
  · apply (transfer hi hn hh hs).mpr
    rw [M.eq]
    exact dvd_mul_left _ _
  · apply (transfer hi hn hh hs).mpr
    rw [M.dual_eq]
    exact dvd_mul_left _ _

def den (f h : ℝ[X]) := M.P*f-M.B*h

def num (f h : ℝ[X]) := M.bottomRight*h-M.topRight*f

def ratio (f h : ℝ[X]) (t : ℝ) := (M.num f h).eval t / (M.den f h).eval t

def slope (f h : ℝ[X]) (t : ℝ) :=
  ((M.num f h).derivative.eval t - M.ratio f h t * (M.den f h).derivative.eval t) /
    (M.den f h).eval t

theorem spectrum (f h : ℝ[X]) :
    C M.σ * M.num f h + M.line * M.den f h = X₀ * f + V * h := by
  unfold num den
  linear_combination f * M.recover_high + h * M.recover_low

variable {t : ℝ} {f h : ℝ[X]}

theorem denominator_at (hz : (X₀ * f + V * h).eval t = 0) :
    X₀.eval t * (M.den f h).eval t = -(M.σ * (nodeProduct a).eval t ^ 2 * h.eval t) := by
  have he := congrArg (eval t) M.eq
  simp only [eval_add,eval_mul,square,eval_pow,eval_C] at he hz
  simp only [den,eval_sub,eval_mul]
  linear_combination M.P.eval t * hz - h.eval t * he

theorem nonzero (hz : (X₀ * f + V * h).eval t = 0)
    (hn : (nodeProduct a).eval t ≠ 0) (hh : h.eval t ≠ 0) :
    (M.den f h).eval t ≠ 0 := by
  intro h0
  have he := M.denominator_at hz
  rw [h0,mul_zero] at he
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero M.pos.ne'
    (pow_ne_zero 2 hn)) hh)) he.symm

theorem on_line (hz : (X₀ * f + V * h).eval t = 0) (hn : (M.den f h).eval t ≠ 0) :
    M.σ * M.ratio f h t + (X₀.coeff 4 * t + M.offset) = 0 := by
  rw [← M.spectrum] at hz
  simp only [line,eval_add,eval_mul,eval_C,eval_X] at hz
  apply mul_right_cancel₀ hn
  rw [add_mul,mul_assoc,ratio,div_mul_cancel₀ _ hn,zero_mul]
  exact hz

theorem same_slope (hz : (X₀ * f + V * h).eval t = 0)
    (hd : (X₀ * f + V * h).derivative.eval t = 0) (hn : (M.den f h).eval t ≠ 0) :
    M.σ * M.slope f h t = -X₀.coeff 4 := by
  have he := M.on_line hz hn
  rw [← M.spectrum,line] at hd
  simp only [derivative_add,derivative_mul,derivative_C,derivative_X,
    zero_mul,zero_add,add_zero,mul_one,eval_add,eval_mul,eval_C,eval_X] at hd
  rw [slope,← mul_div_assoc,div_eq_iff hn]
  linear_combination hd - (M.den f h).derivative.eval t * he

end
end SPR.N9.TripleLine.Column
