import SPR.N8.Corridor566.Switch

/-!
# The same upper spectrum at the switch and the second weak even root
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

omit V in
theorem product_ratio (D : Scene) :
    D.product D.s / D.product 1 =
      (D.τ+D.s)/(D.τ+1) * D.up D.c * D.up D.η *
        D.down D.d * D.down D.k * D.down D.j * D.down D.n := by
  rw [D.product_eq, D.product_eq]
  have hg := D.gp
  unfold up down
  simp only [div_mul_div_comm]
  rw [show D.g*(D.τ+D.s)*(D.s-D.c)*(D.s-D.η)*(D.d-D.s)*(D.k-D.s)*(D.j-D.s)*(D.n-D.s) =
      D.g*((D.τ+D.s)*(D.s-D.c)*(D.s-D.η)*(D.d-D.s)*(D.k-D.s)*(D.j-D.s)*(D.n-D.s)) by
        simp only [mul_assoc]]
  rw [show D.g*(D.τ+1)*(1-D.c)*(1-D.η)*(D.d-1)*(D.k-1)*(D.j-1)*(D.n-1) =
      D.g*((D.τ+1)*(1-D.c)*(1-D.η)*(D.d-1)*(D.k-1)*(D.j-1)*(D.n-1)) by
        simp only [mul_assoc], mul_div_mul_left _ _ hg.ne']

theorem P_ratio :
    (D.up D.a)^2 * (D.up D.b)^2 * (D.down D.m)^2 * (D.down D.p)^2 <
    D.P D.s / D.P 1 := by
  have h₁ := V.growth 1 D.s zero_le_one D.ws (D.sx.trans D.xp')
  have h₂ : (D.down D.p)^2 < D.L D.s / D.L 1 := by
    rw [down, div_pow, div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr D.wp))
      (V.radius _ zero_le_one D.wp)]
    rw [mul_comm]
    exact h₁
  have ha := D.up_pos D.aw
  have hb := D.up_pos D.bw
  have hm := D.down_pos (D.sx.trans D.xm)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h₂ (by positivity))
  unfold P up down
  simp only [mul_pow, div_pow, div_mul_div_comm]
  rw [show (D.m-D.s)^2 = (D.s-D.m)^2 by ring, show (D.m-1)^2 = (1-D.m)^2 by ring]

theorem switch_ratio :
    (D.up D.a)^2 * (D.up D.b)^2 * (D.down D.m)^2 * (D.down D.p)^2 <
      D.s * D.up D.c * D.up D.η * D.down D.d * D.down D.k * D.down D.j * D.down D.n := by
  have he : (D.τ + D.s)/(D.τ + 1) < D.s := by
    rw [div_lt_iff₀ (add_pos D.τp zero_lt_one)]
    linarith only [mul_pos D.τp (sub_pos.mpr D.ws)]
  have ha := D.up_pos D.aw
  have hb := D.up_pos D.bw
  have hm := D.down_pos (D.sx.trans D.xm)
  have hp := D.down_pos (D.sx.trans D.xp')
  have hh := V.P_ratio
  have hs : 0 < D.P D.s := (div_pos_iff_of_pos_right
    (D.start_price.trans V.paid)).mp (lt_trans (by positivity) hh)
  refine hh.trans ((div_lt_div_of_pos_left hs D.start_price V.paid).trans ?_)
  rw [V.saved, product_ratio]
  have hc := D.up_pos D.cw
  have hw := D.up_pos D.ηw
  have hd := D.down_pos D.sd
  have hk := D.down_pos (D.sx.trans D.xk)
  have hj := D.down_pos (D.sx.trans D.xj)
  have hn := D.down_pos (D.sx.trans D.xn)
  gcongr

end Scene.Valid

end
end SPR.N8.Corridor566
