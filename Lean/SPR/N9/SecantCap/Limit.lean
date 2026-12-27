import SPR.N9.SecantCap.Radius

/-!
# The same distance in the fourth price and in the high residue

The short side is controlled by the exact product of distances.
On the long side the bound by one suffices.
-/

noncomputable section
namespace SPR.N9.SecantCap
variable {d J b S : ℝ}

theorem short (hd : 0 < d) (hs : S ≤ 1) (hp : 0 < 1 - d * b)
    (hh : d * (1 + b) ≤ 1)
    (hc : (1 - d) * (J - d) ≤ d ^ 2 * (1 - S)) (hb : 0 < b) :
    (1 - d * b) * S ≤ 1 - J * b := by
  rcases le_total J d with h | h
  · linarith only [mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_right h hb.le]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)]

/-- A single demand exceeds the largest saving at every distance d. -/
theorem outside (hd : 0 < d) (hj : 0 < J) (hr : rate J < 51 / 49)
    (hs : S ≤ 1) (hp : 0 < 1 - d * rate J)
    (hc : 0 < S → (1 - d) * (J - d) ≤ d ^ 2 * (1 - S)) :
    (1 - d * rate J) * S < demand J := by
  have h := half hj hr
  have hb := positive hj
  have hu := first_cost h
  have hb' : 0 < 1 + rate J := by positivity
  rcases lt_or_ge 0 S with h₀ | h₀
  · rcases le_total (d * (1 + rate J)) 1 with h₁ | h₁
    · exact (short hd hs hp h₁ (hc h₀) hb).trans_lt (second_cost h)
    apply lt_of_mul_lt_mul_right _ hb'.le
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hp.le) hb'.le
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hb.le,hu]
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.le h₀).trans_lt
      (pos_of_mul_pos_left (zero_lt_one.trans hu) hb'.le)

end SPR.N9.SecantCap
end
