import SPR.N8.Tail56.Functions
import SPR.N8.Fourth.Contact

/-!
# Differentiating the actual curve, before replacing its width by coefficients
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

open Fourth

def pow (b : Bool) : ℕ := if b then 4 else 3

theorem denom (b : Bool) (t : ℝ) : t ^ 3 * shift b t = t ^ pow b := by
  cases b <;> simp [shift,pow]
  ring

theorem rateDiv {f g : ℝ → ℝ} {a b t : ℝ} (h : Rate t f a)
    (k : Rate t g b) (hg : 0 < g t) :
    Rate t (fun z => f z / g z) (a - b) := by
  unfold Rate at *
  convert h.fun_div k hg.ne' using 1
  field_simp

theorem ratePow (b : Bool) {t : ℝ} (ht : 0 < t) :
    Rate t (fun z => z ^ pow b) (↑(pow b) / t) := by
  unfold Rate
  convert (hasDerivAt_id' t).fun_pow (pow b) using 1
  cases b <;> norm_num [pow] <;> field_simp

theorem curve (B : Data) (b : Bool) {t : ℝ} (ht : B.h < t) (hl : t < B.l) :
    HasDerivAt (test B b) (test B b t * (1 / (t - B.h) + 1 / (t - B.l)+
      slope B.E t-↑(pow b) / t)) t := by
  have hp := B.hpos.trans ht
  have h₁ : Rate t (fun z => z-B.h) (1/(t-B.h)) := by
    unfold Rate
    rw [mul_one_div,div_self (sub_pos.mpr ht).ne']
    exact (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' t)
  have h₂ : Rate t (fun z => B.E.eval z) (slope B.E t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (B.ew.pos _ hp).ne']
    exact B.E.hasDerivAt t
  have h₃ := (((Rate.constant B.δ).mul h₁).mul (Rate.linear hl.ne)).mul h₂
  have h₄ := rateDiv h₃ (ratePow b hp) (pow_pos hp _)
  unfold test
  simpa only [Rate,zero_add,denom] using h₄

end
end SPR.N8.Tail56
