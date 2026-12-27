import SPR.N9.ThirdFloor.Radius

/-!
# Two linear bounds in the small - gain region

Keep the high distance when comparing the early charge. The estimate
for the third row uses a second square, with no division at an endpoint.
-/

noncomputable section
namespace SPR.N9.ThirdFloor

variable {μ q d R N : ℝ}
variable {η U E T : ℝ}

theorem early (hu : 0 < μ) (hd : 0 < d) (ht : d ≤ 9 / 40)
    (hr : 0 < R) (hs : R < 1 / 25)
    (hv : R * (5 + 2 * d) ^ 2 < 3 * μ * (1 - 2 * d) ^ 2)
    (hh : μ * η * U * (1 - R) < R * (1 + d - R)) :
    η * U < 3 / 25 * (1 - 3 * d) := by
  have ha : μ * (η * U) < R * (1 + 25 * d / 24) := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 1 - R)
    linarith only [hh,mul_pos (mul_pos hr hd) (sub_pos.mpr hs)]
  have hb : 25 * (1 + 25 * d / 24) ≤ (5 + 2 * d) ^ 2 * (1 + d / 4) := by
    linarith only [hd,sq_nonneg d,pow_pos hd 3]
  have hc : (1 - 2 * d) ^ 2 * (1 + d / 4) ≤ 1 - 3 * d := by
    linarith only [hd,mul_le_mul_of_nonneg_left ht hd.le,
      mul_le_mul_of_nonneg_left ht (sq_nonneg d)]
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [ha,mul_le_mul_of_nonneg_left hb hr.le,
    mul_lt_mul_of_pos_right hv (show 0 < 1 + d / 4 by positivity),
    mul_le_mul_of_nonneg_left hc hu.le]

theorem product (hu : 0 < μ) (hm : μ ≤ 1 / 3) (hd : 0 < d)
    (he : 0 < E) (hq : 0 < q) (hr : R < 1 / 25)
    (hh : (1 - R) * (d + q) < μ * (E + 2 * d)) :
    16 * q * (E + d) < 17 * μ * E ^ 2 := by
  have ha : 24 * q + 22 * μ * d < 25 * μ * E := by
    linarith only [hh,mul_lt_mul_of_pos_right hr (add_pos hd hq),
      mul_le_mul_of_nonneg_right hm hd.le]
  linarith only [mul_lt_mul_of_pos_right ha (add_pos he hd),
    mul_nonneg hu.le (sq_nonneg (E - 3 * d)),mul_nonneg hu.le (sq_nonneg d)]

theorem share (hu : 0 < μ)
    (he : 0 < E) (ht : 0 < T)
    (ha : 16 * q * (E + d) < 17 * μ * E ^ 2)
    (hh : 17 * μ * E ^ 2 * (1 - U) < 12 * (E + d) * q * T) :
    1 - 3 / 4 * T < U := by
  apply lt_of_mul_lt_mul_left _ (mul_pos hu (sq_pos_of_pos he)).le
  linarith only [hh,mul_lt_mul_of_pos_right ha ht]

end SPR.N9.ThirdFloor
end
