import SPR.N9.Pair115.Slope

/-!
# The two-root test without an artificial unit or prescribed root order
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem separation {v : ℝ} (hv : D.s-D.τ < v) (hw : v ≤ D.rad D.τ) :
    (v-(D.s-D.τ))^2*D.headed D.r < (v-(D.r-D.τ))^2*D.headed D.s := by
  have he := h.lower_ratio hv hw
  rw [h.read_r,D.settled,h.read_s,D.settled] at he
  have ht := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left D.rising_cost D.pp) D.last_r_pos) (sq_pos_of_pos (sub_pos.mpr hv))
  apply lt_of_mul_lt_mul_left _ (mul_pos D.pp D.moved_pos).le
  convert ht.trans_le he using 1 <;> ac_rfl

theorem squared_test {v : ℝ} (hv : D.s-D.τ < v) (hw : v^2 ≤ D.L.val D.τ) :
    (v-(D.s-D.τ))^2*D.headed D.r < (v-(D.r-D.τ))^2*D.headed D.s := by
  apply h.separation hv
  exact le_of_sq_le_sq (by rwa [h.rad_sq]) (show 0 ≤ D.rad D.τ from Real.sqrt_nonneg _)

end Live

end
end SPR.N9.Twelve.Frame
