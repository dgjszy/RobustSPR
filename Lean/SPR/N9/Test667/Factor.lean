import SPR.N9.Test667.Fraction

/-!
# Upper rounding the common gain factor only at positive denominators
-/
namespace SPR.N9.Test667.Fits
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}
variable (h : Fits D c)
include h

theorem den (v : ℕ) :
    Lo (c.den v) (1-val c.I + val c.I * val v) :=
  (Lo.compl (Hi.self c.I) (vle.mpr h.hi |>.trans_eq vone)).add
    ((Lo.self c.I).mul (Lo.self v))

theorem den_pos {v : ℕ} (hv : 0 < c.den v) :
    0 < 1-val c.I + val c.I * val v := by
  apply lt_of_lt_of_le _ (h.den v).le
  exact vzero.symm.trans_lt (vlt.mpr hv)

theorem factor {v : ℕ} (hv : 0 < c.den v) :
    Hi (c.factor v) (1+2*D.P*val c.I/(1-val c.I+val c.I*val v)) := by
  have he := h.P.times 2
  norm_num only [Nat.cast_ofNat] at he
  exact Hi.one.add ((he.mul (Hi.self c.I)).div (h.den v) hv)

theorem one_factor (hv : 0 < c.den (down c.m c.E)) :
    D.surge*(D.U-(1-D.s)*D.A) ≤
    (1+2*D.P*val c.I/(1-val c.I+val c.I*val (down c.m c.E))) *
      (val c.E-(1-D.s)*D.A) :=
  surge h.I.le (mul_pos (sub_pos.mpr D.su) D.Ap).le D.paid_norm.le h.E.le (nn c.m)
    (mul_le_mul_of_nonneg_right h.m.le D.Up.le) (floor_prod _ _) (h.den_pos hv)

theorem two_factor (hv : 0 < c.den (high c.M c.E)) :
    D.n*D.U*D.surge ≤ val (high c.M c.E) *
      (1+2*D.P*val c.I/(1-val c.I+val c.I*val (high c.M c.E))) := by
  have he := surge h.I.le le_rfl (mul_pos D.np D.Up).le (h.M.mul h.E).le
    zero_le_one (by rw [one_mul]) (by rw [one_mul]) (h.den_pos hv)
  rw [sub_zero,sub_zero,mul_comm D.surge,mul_comm (1+_)] at he
  exact he

end
end SPR.N9.Test667.Fits
