import SPR.N9.Panel667.Square

/-!
# Two independent payments for the same first-to-last gain
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

def rate := D.b*(D.r+D.a)/(D.r*(D.p+D.b))

theorem rate_pos : 0 < D.rate :=
  div_pos (mul_pos D.bp (add_pos D.rp D.ap)) (mul_pos D.rp (add_pos D.pp D.bp))

theorem pay : D.w*D.rate < D.w-D.chi*D.a := by
  have hi : D.chi*(1+D.x) < D.firstCharge := by
    have he : D.chi < D.cost := by
      unfold chi cost
      linarith only [div_pos D.up D.Rp,div_pos zero_lt_one D.Rp]
    unfold firstCharge
    linarith only [mul_lt_mul_of_pos_right he D.x0]
  have hh := mul_lt_mul_of_pos_left hi
    (mul_pos (mul_pos D.rp (add_pos D.x0 D.ap)) (add_pos D.x0 D.bp))
  have ht : D.r*(D.x+D.a)*(D.x+D.b)*D.chi < D.w*(D.x*D.r-D.a*D.b) := by
    apply lt_of_mul_lt_mul_right _ (add_pos zero_lt_one D.x0).le
    linarith only [hh,D.charge_lt]
  have hv : D.rate < D.b*(D.r+D.a)/(D.r*(D.x+D.b)) :=
    div_lt_div_of_pos_left (mul_pos D.bp (add_pos D.rp D.ap))
      (mul_pos D.rp (add_pos D.x0 D.bp)) (mul_lt_mul_of_pos_left (add_lt_add_left D.xp D.b) D.rp)
  apply lt_trans (mul_lt_mul_of_pos_left hv D.wp)
  rw [← mul_div_assoc,div_lt_iff₀ (mul_pos D.rp (add_pos D.x0 D.bp))]
  linarith only [ht,mul_pos (mul_pos (mul_pos D.rp D.x0) (add_pos D.x0 D.bp)) D.chip]

theorem ratio_small : D.rate < 1 := by
  apply lt_of_mul_lt_mul_left _ D.wp.le
  linarith only [D.pay,mul_pos D.chip D.ap]

def flow := (D.r+D.b)/(D.u+D.b)
def surge := 1+2*(D.r+D.b)/(D.R-D.r)

theorem flow_pos : 0 < D.flow := div_pos (add_pos D.rp D.bp) (add_pos D.up D.bp)
theorem surge_pos : 0 < D.surge :=
  add_pos zero_lt_one (div_pos (mul_pos (by norm_num) (add_pos D.rp D.bp))
    (sub_pos.mpr D.rR))

theorem surge_bound :
    (D.T+D.c+D.p+D.b)/(D.T-D.r) < D.surge := by
  rw [surge,show (D.T+D.c+D.p+D.b)/(D.T-D.r) =
    1 + (D.c+D.p+D.b+D.r)/(D.T-D.r) by
      have h := sub_pos.mpr D.rT
      field_simp
      ring]
  apply add_lt_add_right
  exact div_lt_div₀ (by linarith only [D.cb,D.pr]) (sub_le_sub_right D.RT.le _) (by linarith only [D.cp,D.pp,D.bp,D.rp]) (sub_pos.mpr D.rR)

end
end SPR.N9.LastSeven.Panel
