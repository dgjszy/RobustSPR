import SPR.N8.Vertical.Sheets

/-!
# An extra factor of t on the reversed even side
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Middle Chord

theorem radial {E : ℝ[X]} (h : Width E) (hz : E.eval 0 = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : b / a ≤ ratio a b E := by
  have hb := ha.trans hab
  rw [ratio,abs_of_pos (h.pos a ha),abs_of_pos (h.pos b hb),div_le_div_iff₀ ha (h.pos a ha)]
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | zero => simp [coeff_zero_eq_eval_zero,hz]
  | succ i =>
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le i)
      (mul_nonneg (mul_pos ha hb).le (h.coeff (i+1)))
    rw [pow_succ,pow_succ]
    linarith only [he]

variable {a b : ℝ} {P Q S F G V : ℝ[X]}

/-- Eliminate the two contacts while retaining both factors b/a. -/
theorem cancel (ha : 0 < a) (hab : a < b) (he : Width V) (hz : V.eval 0 = 0)
    (ea : P.eval a * F.eval a + a * Q.eval a * G.eval a = 0)
    (eb : P.eval b * F.eval b + b * Q.eval b * G.eval b = 0)
    (sa : S.eval a + P.eval a * V.eval a = 0) (sb : S.eval b + P.eval b * V.eval b = 0)
    (ga : G.eval a ≠ 0) (gb : G.eval b ≠ 0) (qa : Q.eval a ≠ 0) (qb : Q.eval b ≠ 0) :
    0 < ratio a b F ∧
      (b / a) ^ 2 * (ratio a b Q * ratio a b G) ≤ ratio a b S * ratio a b F := by
  have hb := ha.trans hab
  have hf := (early_cancel ha hb he hab ea eb sa sb ga gb qa qb).1
  have hs : ratio a b S = ratio a b P * ratio a b V := by
    rw [← ratio_mul,ratio,ratio,eval_mul,eval_mul,eq_neg_of_add_eq_zero_left sa,
      eq_neg_of_add_eq_zero_left sb,abs_neg,abs_neg]
  rw [hs,mul_right_comm (ratio a b P),ratio_cancel ha hb ea eb]
  refine ⟨hf,?_⟩
  have hq := div_pos (abs_pos.mpr qb) (abs_pos.mpr qa)
  have hg := div_pos (abs_pos.mpr gb) (abs_pos.mpr ga)
  have hp : 0 < b/a * (ratio a b Q*ratio a b G) := mul_pos (div_pos hb ha) (mul_pos hq hg)
  convert mul_le_mul_of_nonneg_left (radial he hz ha hab) hp.le using 1
  ring

end
end SPR.N8.Vertical
