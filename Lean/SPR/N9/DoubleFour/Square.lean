import SPR.N9.Ratio.Log

/-!
# Taking a chord of a four-cut polynomial with its actual affine factor
-/

namespace SPR.N9.DoubleFour

noncomputable section


open Polynomial Ratio
variable {a b w y f g : ℝ} {R : ℝ[X]} {L : ℝ → ℝ}

theorem four_square (he : ∀ x, R.eval x = L x * ((x - a) * (x - b) * (x - w) * (x - y)) ^ 2)
    (hf : 0 < L f) (hg : 0 < L g) (h₁ : a < b) (h₂ : b < f) (h₃ : f < g)
    (h₄ : g < w) (h₅ : w < y) :
    growth f g R = changeLog (L f) (L g) +
      2 * (step f g a + step f g b + step f g w + step f g y) := by
  have ha := (sub_pos.mpr (h₁.trans h₂)).ne'
  have ha' := (sub_pos.mpr ((h₁.trans h₂).trans h₃)).ne'
  have hb := (sub_pos.mpr h₂).ne'
  have hb' := (sub_pos.mpr (h₂.trans h₃)).ne'
  have hw := (sub_neg.mpr (h₃.trans h₄)).ne
  have hw' := (sub_neg.mpr h₄).ne
  have hy := (sub_neg.mpr (h₃.trans (h₄.trans h₅))).ne
  have hy' := (sub_neg.mpr (h₄.trans h₅)).ne
  have hv := mul_ne_zero (mul_ne_zero ha hb) hw
  have hv' := mul_ne_zero (mul_ne_zero ha' hb') hw'
  rw [growth,he,he,change_mul hf.ne' hg.ne' (pow_ne_zero 2 (mul_ne_zero hv hy))
    (pow_ne_zero 2 (mul_ne_zero hv' hy'))]
  have e (a b : ℝ) : changeLog (a^2) (b^2) = 2*changeLog a b := by
    simp only [changeLog,Real.log_pow,Nat.cast_ofNat,mul_sub]
  rw [e,change_mul hv hv' hy hy',change_mul (mul_ne_zero ha hb) (mul_ne_zero ha' hb') hw hw',
    change_mul ha ha' hb hb']
  rfl

theorem wider {P E F : ℝ[X]} (hx : P.eval f ≠ 0) (hy : P.eval g ≠ 0)
    (hp : 0 < E.eval f) (hq : 0 < F.eval g) (h₁ : E.eval f < F.eval f)
    (h₂ : F.eval g < E.eval g)
    (h₃ : R.eval f = P.eval f * E.eval f) (h₄ : R.eval g = P.eval g * E.eval g) :
    growth f g P + growth f g F < growth f g R := by
  rw [growth,growth,growth,h₃,h₄,change_mul hx hy hp.ne' (hq.trans h₂).ne']
  exact add_lt_add_right (change_lt (hp.trans h₁) hq hp (hq.trans h₂)
    ((mul_lt_mul_of_pos_right h₂ hp).trans (mul_lt_mul_of_pos_left h₁ (hq.trans h₂)))) _

end
end SPR.N9.DoubleFour

