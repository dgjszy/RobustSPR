import Mathlib.Tactic

/-!
# Two exact reductions of the endpoint budget
-/
namespace SPR.N9.Residues
noncomputable section

variable {r a b c d e f g h i j k : ℝ}

theorem unit_cut (hs : 0 < r) (ha : r * a = 1) (hc : 0 < c)
    (hg : 0 < g) (hh : 0 < h) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) (hu : c * (a + b - c) * d * e * f < g)
    (hb : c < b) :
    h * i * j * d * e * f / (k * g) <
      j / c * (r * h * (r * i) / (r * k)) / (1 + r * b - r * c) := by
  have hp : 0 < 1 + r * b - r * c := by linarith only [mul_lt_mul_of_pos_left hb hs]
  field_simp
  have ht := mul_lt_mul_of_pos_left hu hs
  rw [lt_div_iff₀ (by linarith only [hp])]
  have hh' : r * a * c * d * e * f = c * d * e * f := by rw [ha,one_mul]
  linarith only [ht,hh']

theorem origin_pays (ha : 0 < a) (hr : 0 < r) (hra : r < a)
    (hq : a < b) (hz : b < c) :
    1 < a / b * ((b - r) / (a - r)) * ((c - a) / (c - b)) := by
  have hp := ha.trans hq
  have he : 1 < a / b * ((b - r) / (a - r)) := by
    have := sub_pos.mpr hra
    field_simp
    linarith only [mul_pos hr (sub_pos.mpr hq)]
  exact one_lt_mul_of_lt_of_le he
    ((one_le_div (sub_pos.mpr hz)).mpr (sub_le_sub_left hq.le _))

end
end SPR.N9.Residues
