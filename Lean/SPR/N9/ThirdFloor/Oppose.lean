import SPR.N9.ThirdFloor.Linear

/-!
# The last scalar contradiction below one third

The third and fifth tests confine E to a segment. The remaining
lower bound on the product η U is concave on this segment.
-/

noncomputable section
namespace SPR.N9.ThirdFloor

variable {μ q d R N : ℝ}
variable {η U E T : ℝ}

theorem segment (hd : 0 < d) (he : 0 < E) (ht : E < 4 / 3 * (1 - T))
    (hv : 17 * E ^ 2 < 18 * (E + d) * T) :
    E < 3 / 5 + d / 2 := by
  have ha : (3 / 4 * E - 1) * (E + d) + 17 / 18 * E ^ 2 < 0 := by
    linarith only [hv,mul_lt_mul_of_pos_right ht (add_pos he hd)]
  by_contra! h
  have hx : 0 < 61 / 36 * (E + (3 / 5 + d / 2)) + 3 * d / 4 - 1 := by
    linarith only [h,hd]
  linarith only [ha,mul_nonneg (sub_nonneg.mpr h) hx.le,sq_nonneg (d - 1 / 40),
    sq_nonneg d]

theorem bottom (hd : 0 < d) (ht : d ≤ 9 / 40) (he : 0 < E)
    (hh : E < 3 / 5 + d / 2) :
    3 / 25 * (1 - 3 * d) < (1 - d - E) * (1 / 4 + 9 * E / 16) := by
  have hb : 3 / 25 * (1 - 3 * d) < (1 - d) * (1 / 4:ℝ) := by linarith only [hd]
  have hv : 3 / 25 * (1 - 3 * d) <
      (1 - d - (3 / 5 + d / 2)) * (1 / 4 + 9 * (3 / 5 + d / 2) / 16) := by
    linarith only [ht,mul_le_mul_of_nonneg_right ht hd.le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3 / 5 + d / 2 by positivity)
  linarith only [mul_lt_mul_of_pos_right hb (sub_pos.mpr hh),
    mul_lt_mul_of_pos_right hv he,
    mul_nonneg (mul_pos he (sub_pos.mpr hh)).le (show 0 ≤ 3 / 5 + d / 2 by positivity)]

theorem oppose (hd : 0 < d) (ht : d ≤ 9 / 40)
    (he : 0 < E) (ho : 0 < η) (hg : 1 - d - E < η)
    (ha : E < 4 / 3 * (1 - T)) (hv : 17 * E ^ 2 < 18 * (E + d) * T)
    (hb : 1 - 3 / 4 * T < U) (hc : η * U < 3 / 25 * (1 - 3 * d)) : False := by
  have hu : 1 / 4 + 9 * E / 16 < U := by linarith only [ha,hb]
  have hh := bottom hd ht he (segment hd he ha hv)
  exact (lt_irrefl _) (hc.trans (hh.trans
    (mul_lt_mul hg hu.le (by positivity) ho.le)))

end SPR.N9.ThirdFloor
end
