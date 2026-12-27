import SPR.N9.Plane.Tests

/-!
# Endpoint selection by one affine combination and a positive remainder
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

/-- Dividing the two endpoint tests by z + r yields a concave function. -/
theorem endpoint {r u G Y z w c p : ℝ} (hr : 0 ≤ r) (hu : r ≤ u) (hz : 0 < z)
    (hp : z < p) (hc : z < c) (hy : 0 < Y)
    (h : G * (z + r) * (w + r) < Y * (c + r) * (p + r)) :
    G * z * w < Y * c * p ∨ G * (z + u) * (w + u) < Y * (c + u) * (p + u) := by
  rcases hr.eq_or_lt with h₀|h₀
  · left
    simpa only [← h₀,add_zero] using h
  by_contra! ht
  have hu' := h₀.trans_le hu
  have hs := add_pos hz h₀
  have ht' := add_pos hz hu'
  have ha := mul_le_mul_of_nonneg_left ht.1
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hs.le) ht'.le)
  have hb := mul_le_mul_of_nonneg_left ht.2 (mul_pos (mul_pos h₀ hz) hs).le
  have he := mul_lt_mul_of_pos_left h (mul_pos (mul_pos hu' hz) ht')
  have hd := mul_nonneg (mul_nonneg (mul_pos h₀ hu').le (sub_nonneg.mpr hu))
    (mul_pos (mul_pos hy (sub_pos.mpr hp)) (sub_pos.mpr hc)).le
  linarith only [ha,hb,he,hd]

theorem limit_order {x y : ℝ} (h : x ≤ y) (hu : y < 1) : P.limit x ≤ P.limit y :=
  add_le_add_right (div_le_div_of_nonneg_left (sub_pos.mpr P.pq).le (sub_pos.mpr hu)
    (sub_le_sub_left h _)) _

theorem afford {x y u : ℝ} (h : x ≤ y) (hu : y < 1) (hr : 0 ≤ u)
    (g : P.affordable y u) : P.affordable x u :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left (P.limit_order h hu) _)
    (mul_pos P.Gp (add_pos_of_pos_of_nonneg P.zp hr)).le) g

namespace Tests
variable {P} (g : P.Tests)
include g

theorem ends {w r : ℝ} (h : w ≤ P.ω) (hr : P.r ≤ r) :
    P.affordable w 0 ∨ P.affordable w r := by
  have hh := P.afford h P.w1 P.rp.le g.fourth
  have he := endpoint P.rp.le hr P.zp P.zp' P.zc P.Yp hh
  simpa only [affordable,add_zero] using he
end Tests

end Data

end
end SPR.N9.Plane
