import SPR.N8.Fourth.Contact

/-!
# Relative derivatives of the factors in the contact comparison
-/

namespace SPR.N9.Quartet

noncomputable section


open Polynomial
open SPR.N8.Fourth (Rate)

variable {f g : ℝ → ℝ} {a b t : ℝ}

theorem divide (hf : Rate t f a) (hg : Rate t g b) (hp : 0 < g t) :
    Rate t (fun x => f x / g x) (a - b) := by
  unfold Rate at *
  convert hf.fun_div hg hp.ne' using 1
  field_simp

theorem third (hf : Rate t f a) : Rate t (fun x => f x ^ 3) (3 * a) := by
  simpa only [pow_succ, pow_zero, one_mul,show 2 * a + a = 3 * a by ring] using hf.square.mul hf

theorem rise (h : a < t) : Rate t (fun x => x - a) (1 / (t - a)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_pos.mpr h).ne']
  exact (hasDerivAt_sub_const_iff a).mpr (hasDerivAt_id' t)

theorem down (h : t < a) : Rate t (fun x => a - x) (-(1 / (a - t))) := by
  rw [← div_neg_eq_neg_div,neg_sub]
  exact Rate.linear h.ne

theorem unit (h : 0 < t) : Rate t (fun x => x) (1 / t) := by
  simpa only [sub_zero] using rise h

theorem add_const (h : 0 < t + a) : Rate t (fun x => x + a) (1 / (t + a)) := by
  simpa only [sub_neg_eq_add] using rise (show -a < t by linarith only [h])

theorem polynomial (D : ℝ[X]) (hd : 0 < D.eval t) :
    Rate t (fun x => D.eval x) (D.derivative.eval t / D.eval t) := by
  unfold Rate
  rw [mul_div_cancel₀ _ hd.ne']
  exact D.hasDerivAt t

end
end SPR.N9.Quartet

