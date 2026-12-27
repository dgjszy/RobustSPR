import SPR.N9.Panel667.System

/-!
# Removing the first inner position from the two upper readings
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

def w := D.u-D.r
def L := D.a+D.b-D.a*D.b
def chi := 1-D.u/D.R
def cost := 1+1/D.R

theorem bp : 0 < D.b := D.cp.trans D.cb
theorem ap : 0 < D.a := D.bp.trans_le D.ba
theorem bu : D.b < 1 := D.ba.trans_lt D.au
theorem pp : 0 < D.p := D.x0.trans D.xp
theorem rp : 0 < D.r := D.pp.trans D.pr
theorem up : 0 < D.u := D.rp.trans D.ru
theorem Rp : 0 < D.R := D.up.trans D.ur
theorem wp : 0 < D.w := sub_pos.mpr D.ru
theorem RT : D.R < D.T := by linarith only [D.eq,D.x0,mul_pos D.x0 D.Rp]
theorem tx : D.x < D.T := (D.xp.trans D.pr).trans (D.ru.trans (D.ur.trans D.RT))
theorem tu : D.u < D.T := D.ur.trans D.RT
theorem rR : D.r < D.R := D.ru.trans D.ur
theorem rT : D.r < D.T := D.rR.trans D.RT
theorem Lgt : D.a < D.L := by
  unfold L
  linarith only [mul_pos D.bp (sub_pos.mpr D.au)]
theorem lp : 0 < D.L := D.ap.trans D.Lgt
theorem chip : 0 < D.chi := sub_pos.mpr ((div_lt_one D.Rp).mpr D.ur)
theorem costp : 0 < D.cost := add_pos zero_lt_one (div_pos zero_lt_one D.Rp)

theorem reduced_first :
    D.r*(D.x+D.a)*(D.x+D.b)*(D.T-D.u) <
    D.w*(D.x*D.r-D.a*D.b)*(D.T-D.x) := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (D.xp.trans D.pr)).le
  unfold w
  linarith only [D.first]

theorem rx : D.a*D.b < D.x*D.r := by
  have hp := mul_pos (mul_pos (mul_pos D.rp (add_pos D.x0 D.ap))
    (add_pos D.x0 D.bp)) (sub_pos.mpr D.tu)
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left
    (hp.trans D.reduced_first) (sub_pos.mpr D.tx).le) D.wp.le)

theorem br : D.b < D.r := by
  by_contra! h
  exact D.rx.not_ge (mul_le_mul ((D.xp.trans D.pr).le.trans (h.trans D.ba)) h D.rp.le D.ap.le)

theorem bpw : D.b+D.w < 1 := by
  have he := D.right
  have hv : D.w*(1-D.b+D.r+D.J) < (1-D.b)*(1-D.b+D.J-1) := he
  have ht : 0 < 1-D.b+D.r+D.J := by linarith only [D.rp,D.bu,D.jp]
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [hv,mul_pos (sub_pos.mpr D.bu) (add_pos D.rp zero_lt_one)]

end
end SPR.N9.LastSeven.Panel
