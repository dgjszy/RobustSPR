import SPR.N9.EarlyFour.Interpolate

/-!
# Paying for both jets by a single simple pole

The slope bounds are strict even when the lower quartic has
the same leading coefficient as its upper endpoint.
-/
namespace SPR.N9.EarlyFour
noncomputable section
open RentDrop SlopeDrop

theorem slopes {A B g M N G : ℝ} (hb : 0 < B) (hg : 1 < g)
    (he : A = B * g ^ 2) (hp : 0 < G) (h : Joint G g M N) :
    A - B < G * (A * M) ∧ B * N < G * (A - B) := by
  have hk := zero_lt_one.trans hg
  have ha := mul_pos hb (pow_pos hk 2)
  have hr := pow_pos (sub_pos.mpr hg) 2
  rw [he]
  constructor
  · have hs := mul_lt_mul_of_pos_left h.left ha
    have hn := mul_pos hb (mul_pos (show 0 < 2 * g + 1 by positivity) hr)
    linarith only [hs,hn]
  · have hs := mul_lt_mul_of_pos_left h.right hb
    have hn := mul_pos (mul_pos hb hp) (mul_pos (show 0 < g + 2 by positivity) hr)
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [hs,hn]

theorem payments {a b c v A B M N : ℝ} (ha : a < b) (hc : b < c) (hv : c < v)
    (hl : A - B < ratio a b v * (A * M)) (hr : B * N < ratio a b v * (A - B)) :
    (b - a) * (v - c) * (A - B) / (v - a) < left a b c A B M ∧
    (b - a) * (v - c) * (A - B) / (v - b) < right a b c A B N := by
  have hb := hc.trans hv
  unfold ratio at hl hr
  rw [div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr hb)] at hl hr
  rw [div_lt_iff₀ (sub_pos.mpr (ha.trans hb)),div_lt_iff₀ (sub_pos.mpr hb)]
  unfold left right
  constructor
  · linarith only [mul_lt_mul_of_pos_left hl (sub_pos.mpr (ha.trans hc))]
  · linarith only [mul_lt_mul_of_pos_left hr (sub_pos.mpr hc)]

def base (a b c e z v A B : ℝ) :=
  (e - a) * a * (a - z) * (b - z)^2 * ((b - a) * (v - c) * (A - B) / (v - a)) +
  (b - e) * b * (b - z) * (a - z)^2 * ((b - a) * (v - c) * (A - B) / (v - b)) +
    (b - a)^2 * rebate a b c e z A B

end
end SPR.N9.EarlyFour
