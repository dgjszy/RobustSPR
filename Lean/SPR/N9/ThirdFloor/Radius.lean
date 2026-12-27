import Mathlib.Tactic

/-!
# The first true even root at a small inverse gain

In units of the second lower even root, write q = 1 − P and d = h − 1.
An exact square maximizes the allowance for R. The high distance d
then decreases the maximum quadratically.
-/

noncomputable section
namespace SPR.N9.ThirdFloor

variable {μ q d R N : ℝ}

theorem small_gap (hd : 0 < d) (hm : μ ≤ 1 / 3)
    (hh : (1 - μ) * (1 + d) ^ 2 < 1) : d < 9 / 40 := by
  by_contra! h
  have ha := mul_le_mul_of_nonneg_right hm (sq_nonneg (1 + d))
  linarith only [hh,ha,mul_nonneg (sub_nonneg.mpr h) hd.le,h]

theorem first_cut {w : ℝ} (hd : 0 < q - R) (hw : 0 < 1 - w)
    (he : (1 - q) * R < (q - R) * N) (hn : (1 - w) * (1 + N) < 1 - q) :
    R * (1 - (2 - w) * q) < q * (w - q) := by
  linarith only [mul_lt_mul_of_pos_right he hw,mul_lt_mul_of_pos_left hn hd]

theorem charge {w : ℝ} (hq : 0 < q) (h : q < w) (hw : w ≤ 1 / 3)
    (ht : R * (1 - (2 - w) * q) < q * (w - q)) :
    R < w * q ∧ R * (2 - w) ^ 2 < w ^ 2 := by
  have hp : 0 < 1 - (2 - w) * q := by
    linarith only [mul_pos (hq.trans h) hq,hw,h]
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [ht,sq_nonneg (q * (1 - w))]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [mul_lt_mul_of_pos_right ht (sq_pos_of_pos (by linarith : 0 < 2 - w)),
    sq_nonneg (w - (2 - w) * q)]

theorem radius (hm : μ ≤ 1 / 3) (hr : 0 < R) (hq : 0 < q)
    (hd : 0 < d) (hg : 0 < q - R) (he : (1 - q) * R < (q - R) * N)
    (hn : q - R < N) (hu : (1 - μ) * (1 + d) * (1 + N) < 1 - q) :
    R < μ * q ∧ q < 1 / 4 ∧ R < 1 / 25 ∧
    R * (5 + 2 * d) ^ 2 < 3 * μ * (1 - 2 * d) ^ 2 := by
  let w := 1 - (1 - μ) * (1 + d)
  have hw : 0 < 1 - w := by
    dsimp [w]
    linarith only [hm,hd,mul_le_mul_of_nonneg_right hm hd.le]
  have hw' : w < μ := by
    dsimp [w]
    linarith only [hd,mul_le_mul_of_nonneg_right hm hd.le]
  have ht : (1 - w) * (1 + N) < 1 - q := by simpa [w] using hu
  have ha : q < w := by linarith only [ht,mul_pos hw (hg.trans hn)]
  have hb := hw'.le.trans hm
  obtain ⟨hrq,hrw⟩ := charge hq ha hb (first_cut hg hw he ht)
  have hq' : q < 1 / 4 := by
    have hn' := mul_lt_mul_of_pos_left hn hw
    linarith only [ht,hn',hrq,hb,mul_le_mul_of_nonneg_right hb hq.le,
      mul_le_mul_of_nonneg_right hb (hg.trans hn).le,hn]
  have hw₀ := hq.trans ha
  have hc : (5 + 2 * d) ≤ 3 * (2 - w) := by
    dsimp [w]
    linarith only [hm,mul_le_mul_of_nonneg_right hm hd.le]
  have hf : R * (5 + 2 * d) ^ 2 < 9 * w ^ 2 := by
    have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) hr.le
    linarith only [hv,hrw]
  refine ⟨hrq.trans (mul_lt_mul_of_pos_right hw' hq),hq',?_,?_⟩
  · linarith only [hf,pow_le_pow_left₀ hw₀.le hb 2,
      mul_pos hr hd,mul_nonneg hr.le (sq_nonneg d)]
  have hx : w ≤ μ * (1 - 2 * d) := by
    dsimp [w]
    linarith only [mul_le_mul_of_nonneg_right hm hd.le]
  linarith only [hf,pow_le_pow_left₀ hw₀.le hx 2,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (hw₀.trans hw').le (sq_nonneg (1 - 2 * d)))]

end SPR.N9.ThirdFloor
end
