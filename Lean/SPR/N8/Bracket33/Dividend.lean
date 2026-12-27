import SPR.N8.Tail33.Order

/-!
# The three endpoint signs give a strictly decreasing quotient
-/

namespace SPR.N8.Tail33

noncomputable section

/-- The numerator after cancellation of the first pole. -/
def dividend (h e c d j l t : ℝ) :=
  (h - t) * (e - t) - c * ((d - t) * (j - t)) / (l - t)

namespace Dividend

variable {p q l v t : ℝ} (h e c d j : ℝ)

private theorem chord (hp : t < p) (hq : p < q) (hl : q < l) :
    dividend h e c d j l t / ((p - t) * (q - t)) =
    1 + dividend h e c d j l p / ((q - p) * (p - t)) -
      dividend h e c d j l q / ((q - p) * (q - t)) -
      c * ((l - d) * (l - j)) / ((l - p) * (l - q) * (l - t)) := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hp.trans hq)
  have h₃ := sub_pos.mpr hq
  have h₄ := sub_pos.mpr (hp.trans (hq.trans hl))
  have h₅ := sub_pos.mpr (hq.trans hl)
  have h₆ := sub_pos.mpr hl
  unfold dividend
  field_simp
  ring

/-- Partial fractions compare all points left of p directly.
The three nonconstant coefficients have the same sign. -/
theorem compare (hv : v < t) (hp : t < p) (hq : p < q) (hl : q < l)
    (hc : 0 < c) (hd : d < l) (hj : j < l)
    (hP : dividend h e c d j l p < 0) (hQ : 0 < dividend h e c d j l q) :
    dividend h e c d j l t / ((p - t) * (q - t)) <
      dividend h e c d j l v / ((p - v) * (q - v)) := by
  rw [chord h e c d j hp hq hl, chord h e c d j (hv.trans hp) hq hl]
  have hh := sub_pos.mpr hq
  have h₁ := div_lt_div_of_pos_left (neg_pos.mpr hP) (mul_pos hh (sub_pos.mpr hp))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hv p) hh)
  have h₂ := div_lt_div_of_pos_left hQ (mul_pos hh (sub_pos.mpr (hp.trans hq)))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hv q) hh)
  have hm := mul_pos (sub_pos.mpr (hq.trans hl)) (sub_pos.mpr hl)
  have h₃ := div_lt_div_of_pos_left (mul_pos hc (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hj)))
    (mul_pos hm (sub_pos.mpr (hp.trans (hq.trans hl))))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hv l) hm)
  simp only [neg_div] at h₁
  linarith only [h₁, h₂, h₃]

end Dividend

end
end SPR.N8.Tail33
