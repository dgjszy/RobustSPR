import SPR.N9.ArcPair.Support

/-!
# The single remaining pole in distances from the last weak cubic root
-/
namespace SPR.N9.ArcPair
noncomputable section

def arc (Z H G t : ℝ) := (Z - t) * (t + H) * (t + G) / t
def slope (Z H G t : ℝ) := Z - H - G - 2 * t - Z * H * G / t ^ 2

variable {Z H G x y : ℝ}

theorem jet (hy : 0 < y) :
    HasDerivAt (arc Z H G) (slope Z H G y) y := by
  have di := hasDerivAt_id' y
  unfold arc slope
  convert ((((di.const_sub Z).mul (di.add_const H)).mul
    (di.add_const G)).div di hy.ne') using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem first (hx : 0 < x) (hy : 0 < y) :
    (arc Z H G y - arc Z H G x) * (x * y) =
      (y - x) * ((Z - H - G - x - y) * (x * y) - Z * H * G) := by
  unfold arc
  field_simp
  ring

theorem second (hx : 0 < x) (hy : 0 < y) :
    (arc Z H G x - arc Z H G y + (y - x) * slope Z H G y) * (x * y ^ 2) =
      (y - x) ^ 2 * (Z * H * G - x * y ^ 2) := by
  unfold arc slope
  field_simp
  ring

theorem floor (hh : 0 < H) (hg : 0 < G) (hy : 0 < y) (hz : y < Z) :
    (Z - y) * y < arc Z H G y := by
  unfold arc
  rw [lt_div_iff₀ hy, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right y hg) hy |>.trans
      (mul_lt_mul_of_pos_right (lt_add_of_pos_right y hh) (add_pos hy hg)))
    (sub_pos.mpr hz)

end
end SPR.N9.ArcPair
