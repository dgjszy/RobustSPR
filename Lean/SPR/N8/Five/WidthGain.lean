import SPR.N8.Five.Weights
import SPR.N8.Five.Slack

/-!
# The full cubic width satisfies the derivative comparison
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Middle

def cubicDiv (F : ℝ[X]) (z : ℝ) := z^3/F.eval z

theorem cubicDerivative {F : ℝ[X]} (w : Width F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cubicDiv F) (t ^ 2 * slack F t / (F.eval t) ^ 2) t := by
  convert! ((hasDerivAt_id' t).pow 3).fun_div (F.hasDerivAt t) (w.pos t ht).ne' using 1
  simp only [slack,Pi.pow_apply]
  ring

theorem widthGain {m p k χ : ℝ} (hm : 0 < m) (hp : m < p)
    (hc : 0 < χ) (he : χ < m / p) (hk : 0 < k) (hl : k ≤ p)
    {F : ℝ[X]} (w : Width F) (d : F.natDegree ≤ 3) :
    Gain m p χ k (cubicDiv F) := by
  have hf := hm.trans hp
  have ha := w.pos m hm
  have hb := w.pos p hf
  have hu := Slack.nn w d hm
  have hv := Slack.nn w d hf
  have ht := Slack.mono w d hm hp
  refine ⟨div_pos (by positivity) ha,?_,_,_,cubicDerivative w hm,cubicDerivative w hf,
    by positivity,?_⟩
  · rw [cubicDiv,cubicDiv,div_le_div_iff₀ ha hb]
    linarith only [ht]
  · apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le he.le 2) hk.le)
      (div_nonneg (mul_nonneg (sq_nonneg _) hu) (sq_nonneg _)))
    apply weights ha hb hm hf
    exact reciprocal (by positivity) ht (by positivity) (by positivity)
      hf hm hk hl (Slack.compare w d hm hp)

end
end SPR.N8.Five
