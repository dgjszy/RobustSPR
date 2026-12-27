import SPR.N9.Ratio.Log

/-!
# Purely algebraic transport of a low-root gain
-/

namespace SPR.N9.SplitGain

noncomputable section

open Ratio

def fraction (x c r s : ℝ) := x * (x - c) / ((x - r) * (x - s))

def tilt (c r s v d x : ℝ) := (x - d) / (x - v) * fraction x c r s

def pair (v d z x y : ℝ) :=
  (x - d) / (x - z) * ((y - d) / (y - z)) - (d - v) * (d - z) / ((x - z) * (y - z))

variable {r c s v d x y z a b : ℝ}

theorem increasing (hz : z < v) (hv : v < d) (hd : d < x) (ha : x < a)
    (hy : d < y) (hb : y < b) : pair v d z x y < pair v d z a b := by
  have h := hz.trans hv
  have aux {u t : ℝ} (hu : d < u) (ht : u < t) :
      0 < (u - d) / (u - z) ∧ (u - d) / (u - z) < (t - d) / (t - z) := by
    have hn := sub_pos.mpr (h.trans hu)
    refine ⟨div_pos (sub_pos.mpr hu) hn,
      (div_lt_div_iff₀ hn (sub_pos.mpr (h.trans (hu.trans ht)))).mpr ?_⟩
    linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]
  obtain ⟨hu,hs⟩ := aux hd ha
  obtain ⟨hw,hq⟩ := aux hy hb
  have he := sub_pos.mpr (h.trans hd)
  have hf := sub_pos.mpr (h.trans hy)
  exact sub_lt_sub ((mul_lt_mul_of_pos_right hs hw).trans
    (mul_lt_mul_of_pos_left hq (hu.trans hs)))
    (div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hv) (sub_pos.mpr h)) (mul_pos he hf)
      ((mul_lt_mul_of_pos_left (sub_lt_sub_right hb z) he).trans
        (mul_lt_mul_of_pos_right (sub_lt_sub_right ha z) (sub_pos.mpr (h.trans (hy.trans hb))))))

theorem split (hr : r < s) (hs : s < x) (c : ℝ) : fraction x c r s =
    1 + r * (c - r) / (s - r) / (x - r) + s * (s - c) / (s - r) / (x - s) := by
  have h₁ := sub_pos.mpr (hr.trans hs)
  have h₂ := sub_pos.mpr hs
  have h₃ := sub_pos.mpr hr
  unfold fraction
  field_simp
  ring

theorem difference (hz : z < v) (hx : v < x) (hy : v < y) (d : ℝ) :
    (x - d) / (x - v) / (x - z) - (y - d) / (y - v) / (y - z) =
      (y - x) / ((x - v) * (y - v)) * pair v d z x y := by
  have h₁ := sub_pos.mpr (hz.trans hx)
  have h₂ := sub_pos.mpr (hz.trans hy)
  have h₃ := sub_pos.mpr hx
  have h₄ := sub_pos.mpr hy
  unfold pair
  field_simp
  ring

def scale (v d x y c r s : ℝ) :=
  r * (c - r) / (s - r) * pair v d r x y + s * (s - c) / (s - r) * pair v d s x y - (d - v)

theorem price (hr : r < s) (hs : s < v) (hx : v < x) (hy : v < y) (c d : ℝ) :
    tilt c r s v d x - tilt c r s v d y = (y - x) / ((x - v) * (y - v)) * scale v d x y c r s := by
  have hc : (x - d) / (x - v) - (y - d) / (y - v) = (y - x) / ((x - v) * (y - v)) * (v - d) := by
    have ha := sub_pos.mpr hx
    have hb := sub_pos.mpr hy
    field_simp
    ring
  rw [tilt,tilt,split hr (hs.trans hx),split hr (hs.trans hy),scale]
  linear_combination hc + (r * (c - r) / (s - r)) * difference (hr.trans hs) hx hy d +
    (s * (s - c) / (s - r)) * difference hs hx hy d
end
end SPR.N9.SplitGain

