import SPR.N9.FifthGain.SquarePrice

/-!
# Comparing the two pole budgets in the upper quarter

After division by the positive second lower root we have p ≥ 3/4.
For a = 2-p-r > 1 and y in (0,1), (a+y)²/y decreases as y increases.
On the other side of 1/(1+p) we use the increasing square itself.
-/

noncomputable section
namespace SPR.N9.FifthGain

variable {r p a y T : ℝ}

theorem quarter_numeric (hr : 0 < r) (hs : r + p < 1) (hp : 3 ≤ 4 * p) :
    (1+p)*(2-p-r+1/(1+p))^2 < 4*(2*p-r) := by
  have ha : 0 < 1+p := by linarith only [hp]
  have hy : 1/(1+p) < 7/12 := by
    rw [div_lt_iff₀ ha]
    linarith only [hp]
  have hz : 0 < 2-p-r+1/(1+p) := by linarith only [hs,one_div_pos.mpr ha]
  have hm : (2-p-r+1/(1+p))^2 < (11/6-r)^2 :=
    pow_lt_pow_left₀ (by linarith only [hp,hy]) hz.le (by decide)
  have hk : 4 < (1+p)*(11/3-r) := by
    have hh : (7/4:ℝ)*(41/12) < (1+p)*(11/3-r) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith only [hp])
        (by linarith only [hp,hs]) (by norm_num) ha
    linarith only [hh]
  linarith only [mul_lt_mul_of_pos_left hm ha,mul_lt_mul_of_pos_right hk hr,hp]

theorem square_decreasing {x : ℝ} (ha : 1 < a) (hx : 0 < x) (h : x ≤ y) (hy : y < 1) :
    (a+y)^2*x ≤ (a+x)^2*y := by
  have hx' := h.trans_lt hy
  have he := (mul_lt_of_lt_one_right hx hy).trans hx'
  have hm : x*y < a*a := he.trans (one_lt_mul_of_lt_of_le ha ha.le)
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm.le)]

/-- T costs at most one, and also at most (1+p)y. No lower bound on y is needed. -/
theorem quarter (hr : 0 < r) (hs : r+p < 1) (hp : 3 ≤ 4*p)
    (hy : 0 < y) (hu : y < 1) (h₁ : T ≤ 1) (h₂ : T ≤ (1+p)*y) :
    T * (2-p-r+y)^2 < 4*(2*p-r)*y := by
  have ha : 0 < 1+p := by linarith only [hp]
  have hn := quarter_numeric hr hs hp
  have hm : 1 < 2-p-r := by linarith only [hs]
  rcases le_total y (1/(1+p)) with h|h
  · have hh := pow_le_pow_left₀ (show 0 ≤ 2-p-r+y by linarith only [hy,hm])
      (add_le_add_right h (2-p-r)) 2
    have he := mul_le_mul h₂ hh (sq_nonneg _) (mul_pos ha hy).le
    linarith only [he,mul_lt_mul_of_pos_right hn hy]
  have hh := square_decreasing hm (one_div_pos.mpr ha) h hu
  rw [← mul_div_assoc,mul_one,div_le_iff₀ ha] at hh
  linarith only [hh,mul_lt_mul_of_pos_right hn hy,mul_le_mul_of_nonneg_right h₁
    (sq_nonneg (2-p-r+y))]

end SPR.N9.FifthGain
end
