import SPR.N9.TwoPrices.Ratios

/-!
# Exact same-scale values at three roots, the fifth pin and the upper root
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

theorem actual (t : ℝ) (a b : Bool) :
    (C.sheet a b).eval t = C.Vw.eval t * (C.H a).eval t +
      C.Xw.eval t * (C.F b).eval t := by
  simp only [Terminal.Frame.sheet,Terminal.Frame.Vw,Terminal.Frame.Xw,
    Terminal.Frame.F,Terminal.Frame.H,taylor_eval,Shift.Data.Q,eval_add,eval_mul]

theorem equality {t : ℝ} (h : (C.H false).eval t = 0) :
    C.W true C.v * (fac C t)^2 = frame C t * (C.F true).eval t := by
  have he := transfer C t
  rw [actual,C.Hplus] at he
  rw [C.Hplus] at h
  rw [h,mul_zero,zero_add,same_weak,mul_assoc] at he
  exact mul_left_cancel₀ C.Xpos.ne' he.symm

theorem terminal :
    C.W true C.v * (fac C C.N)^2 = frame C C.N * (C.F true).eval C.N :=
  equality C (by simp [C.Hplus])

theorem start :
    C.W true C.v * (fac C 0)^2 = frame C 0 * (C.F true).eval 0 :=
  equality C (by simp [C.Hplus])

theorem middle :
    C.W true C.v * (fac C C.K)^2 = frame C C.K * (C.F true).eval C.K :=
  equality C (by simp [C.Hplus])

theorem mark :
    C.W true C.v * (fac C C.x)^2 * (C.H true).eval C.x =
      frame C C.x * ((C.F true).eval C.x * (C.H true).eval C.x -
        (C.F false).eval C.x * (C.H false).eval C.x) := by
  have hz : (C.sheet true false).eval C.x = 0 := by
    rw [Terminal.Frame.sheet,taylor_eval,Terminal.Frame.x,sub_add_cancel]
    exact C.five.zero _ _ (by decide) (by decide)
  have he := transfer C C.x
  rw [actual,same_weak] at he hz
  apply mul_left_cancel₀ C.Xpos.ne'
  linear_combination (C.H false).eval C.x * hz - (C.H true).eval C.x * he

end Band

end
end SPR.N9.TwoPrices
