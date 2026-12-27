import SPR.N9.FreeDebit.Ceiling
import SPR.N9.LateMirror.Physical

/-!
# The reflected terminal gap excludes the long tail in a single calculation

All positions in this lemma are measured from the first positive contact.
The cutoff only uses the two actual prices, the reflection and the true order.
-/

noncomputable section
namespace SPR.N9.FreeDebit

theorem reflected_height {v x h j q : ℝ} (hv : 0 < v) (hx : v < x)
    (hj : x < j) (hn : (q - j) ^ 2 < j * (j - x)) (hr : 6 * (j - h) < 5 * (q - j))
    (hq : 17 * v ≤ 2 * q) : 239 * v < 200 * h := by
  have hp := hv.trans (hx.trans hj)
  have he : q ^ 2 < j * (2 * q - v) := by linarith only [hn,mul_pos hp (sub_pos.mpr hx)]
  have hs : 0 < 2 * q - v := by linarith only [hq,hv]
  have hd : 0 < 200 * q ^ 2 - 1868 * v * q + 1434 * v ^ 2 := by
    linarith only [sq_nonneg (2 * q - 17 * v),
      mul_nonneg hv.le (sub_nonneg.mpr hq),sq_pos_of_pos hv]
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [he,hd,mul_lt_mul_of_pos_left hr hs]

theorem paid_cut {v x k h j q : ℝ} (hv : 0 < v) (hx : v < x) (hj : x < j)
    (hk : k < h) (hm : 2 * k < 5 * v) (hn : (q - j) ^ 2 < j * (j - x))
    (hr : 6 * (j - h) < 5 * (q - j)) (hp : 866 * q * (h - v) < 1000 * k * h) :
    2 * q < 17 * v := by
  by_contra! hq
  have ht := reflected_height hv hx hj hn hr hq
  have hh : 0 < h := by linarith only [hv,ht]
  have hvh : 0 < h - v := by linarith only [hv,ht]
  have he : 7361 * v * (h - v) < 1000 * k * h := by
    linarith only [hp,mul_le_mul_of_nonneg_right hq hvh.le]
  by_cases hlow : 239 * v ≤ 200 * k
  · have hk' : 0 < k := by linarith only [hlow,hv]
    have hh' : 7361 * v * (k - v) < 1000 * k * k := by
      have hf := mul_lt_mul_of_pos_right hk (sq_pos_of_pos hv)
      apply lt_of_mul_lt_mul_right _ hh.le
      linarith only [hf,mul_lt_mul_of_pos_right he hk']
    linarith only [hh',mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hm.le),
      mul_nonneg hv.le (sub_nonneg.mpr hlow),sq_pos_of_pos hv]
  · push Not at hlow
    linarith only [he,mul_lt_mul_of_pos_right hlow hh,
      mul_lt_mul_of_pos_left ht hv,sq_pos_of_pos hv]


end SPR.N9.FreeDebit
end
