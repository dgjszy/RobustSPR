import SPR.N9.SingleScale.Outer

/-!
# Positive normalized distances and complementary ratios
-/
noncomputable section
namespace SPR.N9.SingleScale

namespace Layout
variable (t : Layout)

theorem ab : t.a < t.b := t.ae.trans t.eb
theorem rb : t.r < t.b := t.ra.trans t.ab
theorem bs : t.b < t.s := t.bw.trans t.ws
theorem bx : t.b < t.x := t.bw.trans t.xw
theorem cs : t.c < t.s := t.cw.trans t.ws
theorem xv : t.v < t.x := t.vd.trans t.dx
theorem sx : t.s < t.x := t.su.trans (t.uv.trans t.xv)
theorem ix : t.i < t.x := t.iu.trans (t.uv.trans t.xv)
theorem xh : t.x < t.h := t.xb.trans t.bh
theorem xn : t.x < t.ν := t.xh.trans t.hn
theorem xd : t.x < t.δ := t.xn.trans t.nd
theorem bn : t.β < t.ν := t.bh.trans t.hn
theorem mp : 0 < t.μ := div_pos (mul_pos t.rp t.sp) (mul_pos t.cp t.ep)
theorem pp : 0 < t.p := div_pos t.ap t.ep
theorem qp : 0 < t.q := div_pos t.rp t.ap
theorem op : 0 < t.o := div_pos (sub_pos.mpr t.ws) (sub_pos.mpr t.aw)
theorem sigp : 0 < t.σ :=
  div_pos (mul_pos (sub_pos.mpr (t.ab.trans t.bs)) (sub_pos.mpr t.cw))
    (mul_pos (sub_pos.mpr (t.ab.trans t.bc)) (sub_pos.mpr t.ew))
theorem p1 : t.p < 1 := (div_lt_one t.ep).mpr t.ae
theorem q1 : t.q < 1 := (div_lt_one t.ap).mpr t.ra
theorem Xp : 0 < t.X := one_div_pos.mpr t.xp
theorem Ip : 0 < t.I := one_div_pos.mpr (one_pos.trans t.wi)
theorem Vp : 0 < t.V := one_div_pos.mpr (one_pos.trans t.vp)
theorem Tp : 0 < t.T := one_div_pos.mpr (one_pos.trans t.up)
theorem Dp : 0 < t.D := one_div_pos.mpr (one_pos.trans t.dp)
theorem Np : 0 < t.N := one_div_pos.mpr t.np
theorem kp : 0 < t.κ := one_div_pos.mpr t.βp
theorem nk : t.N < t.κ := one_div_lt_one_div_of_lt t.βp t.bn
theorem kX : t.κ < t.X := one_div_lt_one_div_of_lt t.xp t.xb
theorem XD : t.X < t.D := one_div_lt_one_div_of_lt (one_pos.trans t.dp) t.dx
theorem DV : t.D < t.V := one_div_lt_one_div_of_lt (one_pos.trans t.vp) t.vd
theorem VT : t.V < t.T := one_div_lt_one_div_of_lt (one_pos.trans t.up) t.uv
theorem TI : t.T < t.I := one_div_lt_one_div_of_lt (one_pos.trans t.wi) t.iu
theorem I1 : t.I < 1 := (div_lt_one (one_pos.trans t.wi)).mpr t.wi
theorem XT : t.X < t.T := t.XD.trans (t.DV.trans t.VT)
theorem X1 : t.X < 1 := t.XT.trans (t.TI.trans t.I1)
theorem Kp : 0 < t.K := div_pos (sub_pos.mpr t.xb) t.βp
theorem Hp : 0 < t.H := div_pos (sub_pos.mpr t.xh) t.hp
theorem Mp : 0 < t.M := div_pos (sub_pos.mpr t.xn) t.np
theorem Jp : 0 < t.J := div_pos (sub_pos.mpr (t.xh.trans t.hj)) t.jp
theorem Zp : 0 < t.Z := div_pos (sub_pos.mpr t.xd) t.δp

theorem ordered {u v : ℝ} (hu : 0 < u) (h : u < v) :
    (u - t.x) / u < (v - t.x) / v := by
  rw [div_lt_div_iff₀ hu (hu.trans h)]
  linarith only [mul_pos t.xp (sub_pos.mpr h)]

theorem KH : t.K < t.H := t.ordered t.βp t.bh
theorem HM : t.H < t.M := t.ordered t.hp t.hn
theorem HJ : t.H < t.J := t.ordered t.hp t.hj
theorem MZ : t.M < t.Z := t.ordered t.np t.nd
theorem JZ : t.J < t.Z := t.ordered t.jp t.jd
theorem Z1 : t.Z < 1 := (div_lt_one t.δp).mpr (sub_lt_self _ t.xp)
theorem M1 : t.M < 1 := t.MZ.trans t.Z1
theorem J1 : t.J < 1 := t.JZ.trans t.Z1
theorem φp : 0 < t.φ := div_pos t.Hp t.Mp
theorem φ1 : t.φ < 1 := (div_lt_one t.Mp).mpr t.HM
theorem gain : 1 < t.rise :=
  lt_add_of_pos_right _ (mul_pos (div_pos t.bp (sub_pos.mpr t.bx)) t.Hp)

end Layout
end SPR.N9.SingleScale
end
