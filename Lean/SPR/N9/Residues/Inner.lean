import Mathlib.Tactic

/-!
# A lower bound for the first nonconstant width increment
-/
namespace SPR.N9.Residues
noncomputable section

variable {a e x A n w u v y z q : ℝ}

/-- Each inner factor can be bounded before multiplying. -/
theorem inner_step (ha : a < e) (he : e < x) (hx : x < q) :
    (x - e) / (q - x) < (x - a) / (q - x) - (e - a) / (q - e) := by
  rw [lt_sub_iff_add_lt,← lt_sub_iff_add_lt',← sub_div]
  rw [show x - a - (x - e) = e - a by ring]
  exact div_lt_div_of_pos_left (sub_pos.mpr ha) (sub_pos.mpr hx) (sub_lt_sub_left he _)

theorem inner_bill (he : 0 < e)
    (hu : 0 < u) (hv : 0 < v) (hy : 0 < y) (hz : 0 < z)
    (hx : u < x - e) (hA : v < A - e) (hn : y < n - e) (hw : z < w - e) :
    e * (A + x - e) * n * w < x * A * n * w - u * v * y * z := by
  have h (p r s t : ℝ) (hp : 0 < p) (hr : 0 < r) (hs : p < s) (ht : r < t) :
      p * r < s * t :=
    (mul_lt_mul_of_pos_right hs hr).trans (mul_lt_mul_of_pos_left ht (hp.trans hs))
  have hc := h _ _ _ _ hu hv hx hA
  have hd := h _ _ _ _ hy hz (hn.trans (sub_lt_self _ he)) (hw.trans (sub_lt_self _ he))
  have hf := h _ _ _ _ (mul_pos hu hv) (mul_pos hy hz) hc hd
  linarith only [hf]

end
end SPR.N9.Residues
