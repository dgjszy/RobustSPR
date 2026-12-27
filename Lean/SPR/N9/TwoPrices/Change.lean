import SPR.N9.TwoPrices.Make

/-!
# The two original derivatives give a product upper bound
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

theorem change_l {u v z : ℝ} (huv : u < v) (hz : z < u) :
    left z u-left z v = (v-u)*(left z u*left z v) := by
  have hu := sub_pos.mpr hz
  have hv := sub_pos.mpr (hz.trans huv)
  unfold left
  field_simp
  ring

theorem change_r {u v z : ℝ} (huv : u < v) (hz : v < z) :
    right z v-right z u = (v-u)*(right z u*right z v) := by
  have hu := sub_pos.mpr (huv.trans hz)
  have hv := sub_pos.mpr hz
  unfold right
  field_simp
  ring

variable {A : Vertical.Layout} {E : ℝ[X]}

theorem product_cap (B : Width E) (hu : balance A E A.u) (hv : balance A E A.v) :
    left A.c A.u * left A.c A.v ≤
      2*left A.a A.u*left A.a A.v + 2*left A.b A.u*left A.b A.v +
      right A.w A.u*right A.w A.v + 2*right A.y A.u*right A.y A.v +
      3*(1/A.u)*(1/A.v) := by
  have h₀ := sub_pos.mpr A.uv
  have hr := A.rc.trans A.cu
  have hy := A.vw.trans A.wy
  have hj := hy.trans A.yj
  have hd : right A.w A.u * right A.w A.v ≤ right A.d A.u * right A.d A.v :=
    mul_le_mul (one_div_le_one_div_of_le (sub_pos.mpr (A.uv.trans A.vd))
      (sub_le_sub_right A.dw.le _))
      (one_div_le_one_div_of_le (sub_pos.mpr A.vd) (sub_le_sub_right A.dw.le _))
      (right_pos A.vw).le (right_pos (A.uv.trans A.vd)).le
  have hs := B.slope_change A.up A.uv
  rw [show 3*(A.v-A.u)/(A.u*A.v) = 3*(A.v-A.u)*(1/A.u)*(1/A.v) by
    simp only [div_eq_mul_inv,mul_inv]; ring] at hs
  unfold balance at hu hv
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hu,hv,hs,change_l A.uv hr,change_l A.uv (A.ac.trans A.cu),
    change_l A.uv A.bu,change_l A.uv A.cu,change_r A.uv A.vd,change_r A.uv A.vw,
    change_r A.uv hy,change_r A.uv hj,mul_le_mul_of_nonneg_left hd h₀.le,
    mul_pos h₀ (mul_pos (left_pos hr) (left_pos (hr.trans A.uv))),
    mul_pos h₀ (mul_pos (right_pos (A.uv.trans hj)) (right_pos hj))]

end
end SPR.N9.TwoPrices
