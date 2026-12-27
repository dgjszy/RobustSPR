import SPR.N9.TerminalGap.Window

/-!
# The slope required by a short gap

The global product bound on the last contact is used only for y ≥ 2d.
The previous two intervals only use the aspect ratios.
-/
namespace SPR.N9.TerminalGap
noncomputable section

variable {d y x j b : ℝ}

theorem narrow_window (hd : 0 < d) (hy : 0 < y) (hj : 0 < j)
    (hn : y ^ 2 ≤ j * d) (ht : 2 * d ≤ y) :
    2 * y * (1 / (y + d) - 5 / (5 * y + 8 * d) + 1 / (y + j)) ≤ 8/9 := by
  have e : y*(1/(y+d)+1/(y+j)) ≤ 1 := by
    field_simp
    linarith only [hn]
  have f : 5/9 ≤ y * (5/(5*y+8*d)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [ht]
  linarith only [e,f]

theorem shape (hd : 0 < d) (hy : 0 < y) (hx : 0 < x) (hb : 0 < b)
    (hw : 5 * b ≤ 8 * d) (hj : 4 * d ≤ j)
    (hn : y ^ 2 ≤ j * d) (hl : 9 * x ≤ d) (hr : 3 * x ≤ 2 * y) :
    2 * y * (1 / (y + d) - 1 / (y + b) + 1 / (y + j)) ≤ (y - x) / (y + x) := by
  have e : 5/(5*y+8*d) ≤ 1/(y+b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hp : 0 < j := by linarith only [hd,hj]
  have f := mul_le_mul_of_nonneg_left e hy.le
  rcases le_total (2*d) y with h|h
  · have a : 8/9 ≤ (y-x)/(y+x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hl,h,hx]
    linarith only [a,f,narrow_window hd hy hp hn h]
  have g := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (show 0 < y+4*d by positivity) (add_le_add_right hj y)) hy.le
  have he : 2*y*(1/(y+d)-1/(y+b)+1/(y+j)) ≤ window y d := by
    unfold window
    linarith only [f,g]
  rcases le_total (6*y) d with hc|hc
  · refine he.trans ((short_window hy hd hc).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hr]
  refine he.trans ((middle_window hy hd hc h).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl hy.le]

end
end SPR.N9.TerminalGap
