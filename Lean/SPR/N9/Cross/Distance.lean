import SPR.N9.Cross.Order

/-!
# Positive inverse distances measured in units of the second node
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

def dt := (L.v - L.u) / L.v
def left (z : ℝ) := L.v / (L.v - z)
def right (z : ℝ) := L.v / (z - L.v)

variable {z y : ℝ}

theorem tp : 0 < L.dt := div_pos (sub_pos.mpr L.uv) L.vpos
theorem atU : L.v * (1 - L.dt) = L.u := by
  rw [dt,mul_sub,mul_one,mul_div_cancel₀ _ L.vpos.ne']
  ring

theorem lp (hz : z < L.v) : 0 < L.left z := div_pos L.vpos (sub_pos.mpr hz)
theorem rp (hz : L.v < z) : 0 < L.right z := div_pos L.vpos (sub_pos.mpr hz)
theorem rl (hy : y < z) (hz : z < L.v) : L.left y < L.left z :=
  div_lt_div_of_pos_left L.vpos (sub_pos.mpr hz) (sub_lt_sub_left hy _)
theorem rr (hy : y < z) (hz : L.v < y) : L.right z < L.right y :=
  div_lt_div_of_pos_left L.vpos (sub_pos.mpr hz) (sub_lt_sub_right hy _)

theorem lzero : L.left 0 = 1 := by rw [left,sub_zero,div_self L.vpos.ne']

theorem lfrac (hz : z < L.u) : 1 - L.dt * L.left z = (L.u - z) / (L.v - z) := by
  unfold dt left
  have := L.vpos
  have := sub_pos.mpr (hz.trans L.uv)
  field_simp
  ring

theorem rfrac (hz : L.v < z) : 1 + L.dt * L.right z = (z - L.u) / (z - L.v) := by
  unfold dt right
  have := L.vpos
  have := sub_pos.mpr hz
  field_simp
  ring

theorem gap (hz : z < L.u) : L.dt * L.left z < 1 :=
  sub_pos.mp ((L.lfrac hz).symm ▸
    div_pos (sub_pos.mpr hz) (sub_pos.mpr (hz.trans L.uv)))

theorem move_left (hz : z < L.u) : L.left z / (1 - L.dt * L.left z) = L.v / (L.u - z) := by
  rw [L.lfrac hz,left]
  apply div_div_div_cancel_right₀ (sub_pos.mpr (hz.trans L.uv)).ne'

theorem move_right (hz : L.v < z) :
    L.right z / (1 + L.dt * L.right z) = L.v / (z - L.u) := by
  rw [L.rfrac hz,right]
  apply div_div_div_cancel_right₀ (sub_pos.mpr hz).ne'
end Frame

end
end SPR.N9.Cross

