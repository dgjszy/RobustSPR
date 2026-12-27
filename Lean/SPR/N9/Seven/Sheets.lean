import SPR.N9.Seven.Axis

/-!
# Transport of all positive real comparisons without replacing a width
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

variable {g : ℝ} (h : L.Pole g)

theorem q10 (t : ℝ) :
    (L.D.Q true false).eval t =
    L.scale * ((L.stage h).P.E t - (L.stage h).T t * (L.stage h).H t) := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,L.upper h,L.lower h]
  ring

theorem q11 (t : ℝ) :
    (L.D.Q true true).eval t =
    L.scale * ((L.stage h).P.E t - (L.stage h).T t * ((L.stage h).H t + L.gain * L.V.eval t)) := by
  have he : (L.D.Q true true).eval t =
      (L.D.Q true false).eval t + t * L.Y.eval t * L.V.eval t := by
    simp only [Data.Q,V,Y,Data.W,eval_add,eval_mul,eval_sub,eval_X]
    ring
  rw [he,L.q10 h,L.odd h]
  ring

theorem q01 (t : ℝ) :
    (L.D.Q false true).eval t =
    L.scale * ((L.stage h).S t - (L.stage h).T t * (L.gain * L.V.eval t)) := by
  have he : (L.D.Q false true).eval t = L.Q.eval t + t * L.Y.eval t * L.V.eval t := by
    simp only [Data.Q,Q,V,Y,Data.W,eval_add,eval_mul,eval_sub,eval_X]
    ring
  rw [he,L.factor h,L.odd h]
  ring

theorem identity (t : ℝ) :
    (L.stage h).S t + (L.stage h).X t * (L.E.eval t / L.F₁.coeff 4) =
      (L.stage h).P.E t - (L.stage h).T t * (L.stage h).H t := by
  have he : (L.D.Q true false).eval t = L.Q.eval t + L.P.eval t * L.E.eval t := by
    simp only [Data.Q,Q,E,P,Data.W,eval_add,eval_mul,eval_sub]
    ring
  apply mul_left_cancel₀ L.sp.ne'
  rw [mul_add,← L.factor h,← L.even h,← L.q10 h,he]

theorem rising : 0 ≤ L.V.derivative.eval L.w := by
  rw [eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_derivative]
  exact mul_nonneg (mul_nonneg (L.ok.widths true _) (by positivity))
    (pow_nonneg L.middle.pos.le _)

end Frame

end
end SPR.N9.Seven

