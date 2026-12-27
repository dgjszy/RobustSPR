import SPR.N9.Ratio.Log

/-!
# Strict transport of an affine factor between two chords
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio

variable {a b u v y N τ k m : ℝ}

/-- The early displacement does not use any comparison of two odd roots. -/
theorem anchor (ha : 0 < a) (hb : a < b) (hτ : τ < a) (hy : b < y)
    (h : step a b τ + step a b y < step a b 0) : τ*y < a*b := by
  have h₁ := sub_pos.mpr hτ
  have h₂ := sub_pos.mpr (hτ.trans hb)
  have h₃ := sub_pos.mpr hy
  have h₄ := sub_pos.mpr (hb.trans hy)
  have hp := ha.trans hb
  have he : (b-τ)*(y-b)*a < (a-τ)*(y-a)*b := by
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos h₂ h₃) ha) (mul_pos (mul_pos h₁ h₄) hp),
      Real.log_mul (mul_pos h₂ h₃).ne' ha.ne',Real.log_mul h₂.ne' h₃.ne',
      Real.log_mul (mul_pos h₁ h₄).ne' hp.ne',Real.log_mul h₁.ne' h₄.ne']
    unfold step changeLog at h
    rw [sub_zero,sub_zero,← neg_sub y a,← neg_sub y b,Real.log_neg_eq_log,
      Real.log_neg_eq_log] at h
    linarith only [h]
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp
  linarith only [he]

theorem price_iff {q : ℝ[X]} (hb : a < b) (hy : b < y) (hn : y < N)
    (ha : 0 < q.eval a) (hp : 0 < q.eval b) :
    step a b y + growth a b q < step a b N ↔
      q.eval b * (y-b) * (N-a) < q.eval a * (y-a) * (N-b) := by
  have h₁ := sub_pos.mpr (hb.trans hy)
  have h₂ := sub_pos.mpr hy
  have h₃ := sub_pos.mpr (hb.trans (hy.trans hn))
  have h₄ := sub_pos.mpr (hy.trans hn)
  rw [← Real.log_lt_log_iff (mul_pos (mul_pos hp h₂) h₃) (mul_pos (mul_pos ha h₁) h₄),
    Real.log_mul (mul_pos hp h₂).ne' h₃.ne',Real.log_mul hp.ne' h₂.ne',
    Real.log_mul (mul_pos ha h₁).ne' h₄.ne',Real.log_mul ha.ne' h₁.ne']
  rw [step,step,← neg_sub y a,← neg_sub y b,← neg_sub N a,← neg_sub N b,change_neg,change_neg]
  unfold growth changeLog
  constructor <;> intro h <;> linarith only [h]

theorem shift (hab : a < b) (hu : b < u) (hv : u < v) (hy : v < y) (hn : y < N)
    (hk : 0 ≤ k)
    (he : (k * b + m) * (y - b) * (N - a) < (k * a + m) * (y - a) * (N - b)) :
    (k*v+m)*(y-v)*(N-u) < (k*u+m)*(y-u)*(N-v) := by
  have h : k*(y-b)*(N-a) < (k*a+m)*(N-y) := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hab)).mp
    linarith only [he]
  have h' : k*(y-v)*(N-u) < (k*u+m)*(N-y) := by
    have hb := hu.trans hv
    have hyb := hb.trans hy
    have ha := hab.trans hu
    have he' : N > u := hv.trans (hy.trans hn)
    exact lt_of_le_of_lt (by gcongr : k*(y-v)*(N-u) ≤ k*(y-b)*(N-a)) (h.trans_le (by gcongr))
  linarith only [mul_lt_mul_of_pos_left h' (sub_pos.mpr hv)]

end
end SPR.N9.Arc

