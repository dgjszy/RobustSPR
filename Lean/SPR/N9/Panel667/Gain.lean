import SPR.N9.Panel667.Ratio

/-!
# Passing to the smaller height and keeping both bounds on the gain
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

theorem monotone :
    D.c/((D.u+D.c)*(D.p+D.c)) < D.b/((D.u+D.b)*(D.p+D.b)) := by
  have hp := mul_pos (add_pos D.up D.cp) (add_pos D.pp D.cp)
  have hq := mul_pos (add_pos D.up D.bp) (add_pos D.pp D.bp)
  rw [div_lt_div_iff₀ hp hq]
  have hh : D.c*D.b < D.u*D.p := by
    have ha := mul_le_mul_of_nonneg_right (D.cb.le.trans D.ba) D.bp.le
    have he := mul_lt_mul D.xp D.ru.le D.rp D.pp.le
    rw [mul_comm D.u]
    exact ha.trans_lt (D.rx.trans he)
  linarith only [mul_pos (sub_pos.mpr hh) (sub_pos.mpr D.cb)]

def principal := (D.r+D.a)*(D.r+D.b)*D.w/D.r

theorem principal_pos : 0 < D.principal :=
  div_pos (mul_pos (mul_pos (add_pos D.rp D.ap) (add_pos D.rp D.bp)) D.wp) D.rp

theorem raw_second (h : D.b < D.a) :
    D.a-D.c < D.c/((D.u+D.c)*(D.p+D.c))*((D.T+D.c+D.p+D.b)/(D.T-D.r))*D.principal := by
  have h₁ := sub_pos.mpr D.rT
  have h₂ := add_pos D.up D.cp
  have h₃ := add_pos D.pp D.cp
  have h₄ := D.rp
  unfold principal w
  field_simp
  convert D.second h using 1 <;> ac_rfl

theorem gain : D.a-D.b < D.flow*D.surge*D.w*D.rate := by
  have hp := mul_pos (mul_pos (mul_pos D.flow_pos D.surge_pos) D.wp) D.rate_pos
  rcases D.ba.eq_or_lt with he|he
  · exact (sub_nonpos.mpr he.symm.le).trans_lt hp
  have hs := add_pos (add_pos (add_pos (D.rp.trans D.rT) D.cp) D.pp) D.bp
  have hc := mul_lt_mul D.monotone D.surge_bound.le (div_pos hs (sub_pos.mpr D.rT))
    (div_pos D.bp (mul_pos (add_pos D.up D.bp) (add_pos D.pp D.bp))).le
  have hr := (D.raw_second he).trans (mul_lt_mul_of_pos_right hc D.principal_pos)
  apply (sub_lt_sub_left D.cb _).trans
  convert hr using 1
  simp only [flow,rate,principal,div_eq_mul_inv,mul_inv_rev]
  ring

theorem gain_left : D.a-D.b < D.flow*D.surge*(D.w-D.chi*D.a) := by
  have he := D.gain
  rw [mul_assoc _ D.w] at he
  exact he.trans (mul_lt_mul_of_pos_left D.pay (mul_pos D.flow_pos D.surge_pos))

theorem gain_cap : D.a < 5*D.u := by
  have hh : D.surge*D.w ≤ D.w+2*(D.r+D.b) := by
    rw [surge,add_mul,one_mul,div_mul_eq_mul_div,add_le_add_iff_left,
      div_le_iff₀ (sub_pos.mpr D.rR)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right D.ur.le _) (by linarith [D.bp,D.rp])
  have ht : D.flow*D.surge*D.w < 2*(D.r+D.b) := by
    rw [mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh D.flow_pos.le)
    rw [flow,div_mul_eq_mul_div,div_lt_iff₀ (add_pos D.up D.bp)]
    unfold w
    linarith only [mul_pos (add_pos D.rp D.bp) (sub_pos.mpr D.ru)]
  have hk := mul_lt_mul_of_pos_left D.ratio_small
    (mul_pos (mul_pos D.flow_pos D.surge_pos) D.wp)
  linarith only [hk,D.gain,ht,D.br,D.ru]

end
end SPR.N9.LastSeven.Panel
