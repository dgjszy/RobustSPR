import SPR.N8.Five.Pole
import SPR.N8.Five.Slack

/-!
# Bounding the derivative of the interpolation deficit at m
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

theorem deficit :
    ∃ d, HasDerivAt (fun t => B.D.eval t / (I.ω * B.U t)) d B.m ∧
      B.m * d < B.D.eval B.m / (I.ω * B.U B.m) := by
  have ht := B.pm'
  have hd := B.dw.pos _ ht
  have hu := B.Ulate B.vm
  have hw := I.wp
  have he (a : ℝ) : HasDerivAt (fun t => t-a) 1 B.m :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' B.m)
  have hf : HasDerivAt B.U ((B.m-B.v)+(B.m-B.u)) B.m := by
    simpa only [one_mul,mul_one] using! (he B.u).mul (he B.v)
  refine ⟨_,(B.D.hasDerivAt B.m).fun_div (hf.const_mul I.ω) (mul_pos hw hu).ne',?_⟩
  have h₁ : 2*B.U B.m < B.m*((B.m-B.v)+(B.m-B.u)) := by
    unfold Layout.U
    linarith only [mul_pos B.upos (sub_pos.mpr B.vm),mul_pos B.vpos
      (sub_pos.mpr (um (B := B)))]
  have h₂ := Slack.nn B.dw B.dd ht
  unfold slack at h₂
  field_simp
  linarith only [mul_lt_mul_of_pos_right h₁ hd,mul_nonneg h₂ hu.le]

end Interp

end
end SPR.N8.Five
