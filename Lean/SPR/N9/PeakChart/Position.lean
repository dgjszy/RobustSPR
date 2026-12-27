import SPR.N9.RiseData.Fall

/-!
# The projective map determined by the actual peak

The peak row becomes the pole of the map. All low rows, the first
two true roots on each side and the first five weak roots lie strictly
below this pole. The first row is still allowed to equal zero.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

def T := M.t q.j
def den (t : ℝ) := 1 - t / T q
def image (t : ℝ) := t / den q t

theorem tp : 0 < T q := (row M q.j q.hj).tp
theorem ht : h M < T q := (row M q.j q.hj).weak
theorem it : I M < T q := (row M q.j q.hj).hi
theorem zt : z M < T q := (zI M).trans (it q)

variable {j t : ℝ}

theorem pos (ht : t < T q) : 0 < den q t :=
  sub_pos.mpr ((div_lt_one (tp q)).mpr ht)

theorem zero : image q 0 = 0 := zero_div _

theorem gap (hj : j < T q) (ht : t < T q) :
    image q j - image q t = (j - t) / (den q j * den q t) := by
  rw [image,image,div_sub_div _ _ (pos q hj).ne' (pos q ht).ne']
  congr 1
  unfold den
  field_simp [(tp q).ne']
  ring

theorem strict (hjt : j < t) (ht : t < T q) : image q j < image q t := by
  rw [← sub_pos,gap q ht (hjt.trans ht)]
  exact div_pos (sub_pos.mpr hjt) (mul_pos (pos q ht) (pos q (hjt.trans ht)))

theorem anti (hjt : j < t) : den q t < den q j :=
  sub_lt_sub_left (div_lt_div_of_pos_right hjt (tp q)) _

theorem lower {x y : ℝ} (hx : x < y) (hy : y < t) (ht : t < T q) :
    (image q y - image q x) * (t - y) < (image q t - image q y) * (y - x) := by
  have hyt := hy.trans ht
  have hxt := hx.trans hyt
  have ha := pos q ht
  have hb := pos q hyt
  have hc := pos q hxt
  rw [gap q hyt hxt,gap q ht hyt]
  field_simp
  linarith only [mul_lt_mul_of_pos_right (anti q (hx.trans hy))
    (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))]

end SPR.N9.PeakChart
end
