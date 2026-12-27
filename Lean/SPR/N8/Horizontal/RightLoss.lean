import SPR.N8.Horizontal.Transfer

/-!
# The full right-window payment
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem cut_pos {x μ : ℝ} (hp : 0 < x) (ht : x < 1) (hm : μ ≤ 1) :
    0 < 1 - x * μ := sub_pos.mpr ((mul_le_of_le_one_right hp.le hm).trans_lt ht)

theorem transfer {μ : ℝ} (hm : 0 ≤ μ) (ht : μ ≤ 1) :
    (1 - F.s * F.A * μ) * (1 - F.J * μ) * (1 - F.J) ≤
      (1 - F.s * F.I * μ) * (1 - F.s * F.lastRoot * μ) * (1 - F.s * F.R) := by
  have ha := cut_pos (mul_pos F.sp F.AP) ((mul_lt_of_lt_one_right F.sp F.At).trans F.st) ht
  have hs := cut_pos F.sp F.st ht
  have hg := sub_pos.mpr (F.sr.trans F.ht)
  have h := F.shift₂ (F.s*μ) (mul_nonneg F.sp.le hm)
  have h₁ := mul_le_mul_of_nonneg_right h hg.le
  have h₂ := mul_le_mul_of_nonneg_left (F.shift₃ ht) ha.le
  have hj := sub_pos.mpr F.jt
  have hh := mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_right F.sj.le hm) 1)
    (sub_le_sub_left F.reach.le 1) hj.le hs.le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh ha.le]

def factor (μ : ℝ) := (1-F.s*F.I*μ)*(1-F.s*F.lastRoot*μ)*(1-F.s*F.R)*(1-F.s*F.P)

theorem saved {μ : ℝ} (hm : 0 ≤ μ) (ht : μ ≤ 1) :
    (1 - F.s * F.A * μ) ^ 2 * (1 - F.s * F.B * μ) ^ 2 * (1 - F.s * F.O) ^ 4 * ((1 - F.J * μ) *
      (1 - F.J)) ≤
      F.factor μ * (1 - F.s * F.O * μ) ^ 4 := by
  have ho := mul_pos F.sp F.OP
  have hs := (mul_lt_of_lt_one_right F.sp F.ot).trans F.st
  have hp := sub_pos.mpr hs
  have ha := cut_pos (mul_pos F.sp F.AP) ((mul_lt_of_lt_one_right F.sp F.At).trans F.st) ht
  have hb := cut_pos (mul_pos F.sp F.bp) ((mul_lt_of_lt_one_right F.sp F.Bt).trans F.st) ht
  have hx := cut_pos ho hs ht
  have hj := cut_pos F.jp F.jt ht
  have hq := sub_pos.mpr F.jt
  have hy := mul_le_mul (F.transfer hm ht) (F.shift₁ ht) (mul_pos ha hp).le
    ((mul_pos (mul_pos ha hj) hq).le.trans (F.transfer hm ht))
  have hz := mul_le_mul (pow_le_one₀ hb.le
    (sub_le_self _ (mul_nonneg (mul_pos F.sp F.bp).le hm)) (n := 2))
    (pow_le_pow_left₀ hp.le (sub_le_sub_left (mul_le_of_le_one_right ho.le ht) 1) 3)
    (by positivity) zero_le_one
  have he := mul_le_mul hy hz (by positivity)
    (le_trans (by positivity) hy)
  unfold factor
  convert he using 1 <;> ring

end Scale

end
end SPR.N8.Horizontal
