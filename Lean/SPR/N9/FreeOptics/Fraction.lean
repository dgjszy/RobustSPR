import SPR.N9.FreeOptics.Data

/-!
# Moving the two true roots outward by one shared divided difference
-/

noncomputable section
namespace SPR.N9.FreeOptics

def pair (c x y : ℝ) := x * y / (c + x + y)

theorem raise_left {c x y z : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hxz : x < z) :
    pair c x y < pair c z y := by
  have hz := hx.trans hxz
  rw [pair,pair,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos (sub_pos.mpr hxz) hy) (add_pos hc hy)]

theorem raise_both {c x y z t : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hxz : x < z) (hyt : y < t) : pair c x y < pair c z t := by
  have hz := hx.trans hxz
  refine (raise_left hc hx hy hxz).trans ?_
  simpa only [pair,mul_comm z,add_assoc,add_comm z] using raise_left hc hy hz hyt

variable {z i q t u : ℝ}
def rate (z i q t : ℝ) := (t - z) * (t - i) / (t - z + (q - i))

theorem room_gain (hz : z < i) (hi : i < t) (ht : t < u) (hu : u < q) :
    rate z i q u < rate z i q t + (u - t) := by
  have ht' := sub_pos.mpr (hz.trans hi)
  have hu' := sub_pos.mpr ((hz.trans hi).trans ht)
  have hq := sub_pos.mpr (hi.trans (ht.trans hu))
  have he {r : ℝ} (hr : 0 < r - z) :
      rate z i q r = r - q + (q - z) * (q - i) / (r - z + (q - i)) := by
    have := add_pos hr hq
    unfold rate
    field_simp
    ring
  rw [he hu',he ht']
  have hh := div_lt_div_of_pos_left
    (mul_pos (sub_pos.mpr (hz.trans (hi.trans (ht.trans hu)))) hq)
    (add_pos ht' hq) (add_lt_add_left (sub_lt_sub_right ht z) (q - i))
  linarith only [hh]

theorem room_move {a b g : ℝ} (hz : z < i) (hi : i < t) (ht : t < u) (hu : u < q)
    (hb : 0 < b) (hg : b < g) (he : b * rate z i q t ≤ (t - a - b) * g) :
    b * rate z i q u < (u - a - b) * g := by
  have hh := mul_lt_mul_of_pos_left (room_gain hz hi ht hu) hb
  linarith only [hh,he,mul_lt_mul_of_pos_right hg (sub_pos.mpr ht)]


end SPR.N9.FreeOptics
end
