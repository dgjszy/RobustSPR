import SPR.N9.Diagonal.Cancel

/-!
# An elementary cancellation of the scale using one negative evaluation
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem pos_l : 0 < L.l := L.last.pos.trans L.yl
theorem pos_z : 0 < L.z := L.final.pos.trans L.qz
theorem zq : 0 < L.z-L.q := sub_pos.mpr L.qz

theorem normal : L.l*L.S₀ < (L.S+L.p)*L.q := by
  have h := mul_lt_mul_of_pos_left L.sum_cap L.pos_l
  linarith only [h,mul_lt_mul_of_pos_left L.lq L.Sp,mul_lt_mul_of_pos_right L.lp L.final.pos]

theorem cover : L.l*(L.z-L.q)*L.S₀ < L.S * L.z^2 := by
  have h : 4*(L.z-L.q)^2*L.q < L.z^3 := by
    have ht := mul_nonneg (sq_nonneg (L.z-2*L.q)) L.zq.le
    linarith only [ht,mul_pos (sq_pos_of_pos L.pos_z) L.final.pos]
  have g := strict_prod L.cap h (mul_pos (sq_pos_of_pos (add_pos L.Sp L.pen.pos)) L.final.pos)
    (show 0 < 4*(L.z-L.q)^2*L.q by have := L.zq; have := L.final.pos; positivity)
  have hc : ((L.S+L.p)*L.q*(L.z-L.q))^2 < (L.S*L.z^2)^2 := by
    linarith only [g]
  have hu : (L.S+L.p)*L.q*(L.z-L.q) < L.S*L.z^2 :=
    lt_of_pow_lt_pow_left₀ 2 (mul_pos L.Sp (sq_pos_of_pos L.pos_z)).le hc
  rw [mul_right_comm]
  exact (mul_lt_mul_of_pos_right L.normal L.zq).trans hu

theorem factors : 0 < (L.l-L.y)*(L.l+L.y) :=
  mul_pos (sub_pos.mpr L.yl) (add_pos L.pos_l L.last.pos)

theorem lower_scale : 2 * L.K false * ((L.l-L.y)*(L.l+L.y)) <
    L.l * (L.z-L.q) * (2*L.l+L.y) := by
  have h := (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ L.lp L.pos_l.le
    (by decide : 2 ≠ 0)) L.mp).trans L.small
  have hd := L.dh.trans L.hy
  have ha := mul_lt_mul_of_pos_left hd L.pos_l
  have hb := mul_lt_mul_of_pos_right L.extend L.last.pos
  have he : 2*L.l*L.ε < (L.z-L.q)*(2*L.l+L.y) := by
    linarith only [ha,hb,mul_lt_mul_of_pos_right L.lp L.last.pos,
      mul_lt_mul_of_pos_left L.ε_lt L.pos_l]
  unfold m at h
  linarith only [h,mul_lt_mul_of_pos_left he L.pos_l]

theorem upper_scale : 2 * L.K true * ((L.l-L.y)*(L.l+L.y)) <
    L.z^2*(2*L.l+L.y) := by
  have ht := mul_le_mul_of_nonneg_right L.scale L.factors.le
  have hu := mul_lt_mul_of_pos_right L.lower_scale L.S₀p
  have hh := mul_lt_mul_of_pos_right L.cover (by
    linarith only [L.pos_l,L.last.pos] : 0 < 2*L.l+L.y)
  apply lt_of_mul_lt_mul_right _ L.Sp.le
  linarith only [ht,hu,hh]

end
end SPR.N9.Diagonal.Layout

