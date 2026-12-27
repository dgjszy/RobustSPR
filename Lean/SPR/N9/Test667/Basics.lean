import SPR.N9.Test667.Fits

/-!
# Enclosing the two complementary coordinates and the mandatory height
-/
namespace SPR.N9.Test667.Fits
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}
variable (h : Fits D c)
include h

theorem m : Lo c.m D.n := Lo.compl h.T D.du.le
theorem M : Hi c.M D.n := Hi.compl h.t D.du.le
theorem y : Lo c.y D.Y := Lo.compl (h.M.mul h.E) (by
  have hy := D.Yp
  unfold Panel.Y at hy
  linarith)
theorem Y : Hi c.Y D.Y := Hi.compl (h.m.mul h.e) (by
  have hy := D.Yp
  unfold Panel.Y at hy
  linarith)

theorem P : Hi c.P D.P := h.Y.add (h.M.mul h.B)
theorem upper_a : Hi (min unit (high c.T c.A)) D.a :=
  (Hi.one.to D.ap.le D.au.le).best (D.dA ▸ h.T.mul h.A)

theorem level : val c.level < D.A := by
  have hm := h.m.times 12
  have hn := (Lo.one.times 21).add hm
  have hu := (Hi.one.times 28).div hn (by unfold unit; omega)
  norm_num only [Nat.cast_ofNat,mul_one] at hu
  have hp := D.np
  have hd := D.dp
  have he := Lo.one.div (h.T.add hu) (by positivity)
  apply he.le.trans_lt
  convert D.height_A using 1
  field_simp
  ring

theorem minimum : Lo c.minimum (D.s/(1+D.P*D.s)) := by
  have hp := add_pos zero_lt_one (mul_pos D.Pp D.sp)
  have hh := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg D.Pp.le (nn c.i))
  apply (Lo.self c.i |>.div (Hi.one.add (h.P.mul (Hi.self c.i))) hh).to
  rw [div_le_div_iff₀ hh hp]
  linarith only [h.i.le]

theorem gain : val c.gain < D.A :=
  (h.minimum.div h.T D.dp).le.trans_lt D.pole_a

theorem x : Lo c.x D.X :=
  (h.minimum.div h.upper_a D.ap).to D.pole_x.le

theorem L : Lo c.L D.A :=
  h.a.best (Lo.best h.level.le h.gain.le)

end
end SPR.N9.Test667.Fits
