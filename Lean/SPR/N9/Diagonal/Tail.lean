import SPR.N9.Diagonal.Pole

/-!
# A finite difference for the two remaining poles
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


def tail (x : ℝ) := (x+L.g)*(x-L.y)^2/(x*(x-L.l))

theorem lz : L.l < L.z := L.lq.trans L.qz
theorem yz : L.y < L.z := L.yl.trans L.lz
theorem wz : L.w < L.z := L.wy.trans L.yz
theorem bz : L.b < L.z := L.bw.trans L.wz
theorem az : L.a < L.z := L.ab.trans L.bz

theorem tail_pos : 0 < L.tail L.z :=
  div_pos (mul_pos (add_pos L.pos_z L.gp) (sq_pos_of_pos (sub_pos.mpr L.yz)))
    (mul_pos L.pos_z (sub_pos.mpr L.lz))

private theorem split {x : ℝ} (hx : L.l < x) :
    L.tail x = x+(L.g+L.l-2*L.y) +
      (L.l+L.g)*(L.l-L.y)^2/L.l/(x-L.l) - L.g*L.y^2/L.l/x := by
  have hl := L.pos_l
  have hh := hl.trans hx
  have ht := sub_pos.mpr hx
  unfold tail
  field_simp
  ring

private theorem finite {x y c : ℝ} (hx : 0 < x) (hy : x < y) (hc : c < x ^ 2) :
    x+c/x < y+c/y := by
  have h := hx.trans hy
  have hp : 0 < (y-x)*(x*y-c) :=
    mul_pos (sub_pos.mpr hy) (sub_pos.mpr
      (hc.trans (by rw [sq]; exact mul_lt_mul_of_pos_left hy hx)))
  field_simp
  linarith only [hp]

theorem tail_lt (t : Pin L.D 8 false) : L.tail L.z < L.tail t.t := by
  have ht : L.z < t.t := t.left 8 (by decide) (by decide)
  rw [L.split L.lz,L.split (L.lz.trans ht)]
  have he := finite (sub_pos.mpr L.lz) (sub_lt_sub_right ht L.l)
    ((div_lt_iff₀ L.pos_l).mpr ((L.residue t).trans_eq (mul_comm _ _)))
  have hh := div_lt_div_of_pos_left
    (div_pos (mul_pos L.gp (sq_pos_of_pos L.last.pos)) L.pos_l) L.pos_z ht
  linarith only [he,hh]

end
end SPR.N9.Diagonal.Layout

