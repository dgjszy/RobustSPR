import SPR.N8.Corridor566.Order

/-!
# Ordered positions on the positive part of the translated ray
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Order

variable (D : Order)

theorem τp : 0 < D.τ := D.αp.trans D.ατ
theorem ae : D.a < D.η := D.aρ.trans D.ρη
theorem ab : D.a < D.b := D.ae.trans D.ηb
theorem ac : D.a < D.c := D.ab.trans D.bc
theorem rw : D.r < 1 := D.ra.trans D.aw
theorem wA : 1 < D.A := D.wi.trans D.iA
theorem wd : 1 < D.d := D.wv.trans D.vd
theorem wk : 1 < D.k := D.wx.trans D.xk
theorem wn : 1 < D.n := D.wk.trans D.kn
theorem wj : 1 < D.j := D.wn.trans (D.nm.trans D.mj)
theorem iv : D.i < D.v := D.iA.trans D.Av
theorem vx : D.v < D.x := D.vd.trans D.dx
theorem ix : D.i < D.x := D.iv.trans D.vx
theorem sd : D.s < D.d := D.sv.trans D.vd
theorem sx : D.s < D.x := D.sd.trans D.dx
theorem xh : D.x < D.h := D.xk.trans D.kh
theorem xY : D.x < D.Y := D.xk.trans D.kY
theorem xγ : D.x < D.γ := D.xY.trans D.Yγ
theorem xn : D.x < D.n := D.xk.trans D.kn
theorem xm : D.x < D.m := D.xn.trans D.nm
theorem xj : D.x < D.j := D.xm.trans D.mj
theorem xp' : D.x < D.p := D.xj.trans D.jp
theorem xB : D.x < D.B := D.xp'.trans D.pB
theorem nδ : D.n < D.δ := D.nm.trans (D.mj.trans (D.jp.trans (D.pB.trans D.Bδ)))
theorem xδ : D.x < D.δ := D.xn.trans D.nδ
theorem xO : D.x < D.O := D.xδ.trans D.δO
theorem Bl : D.B < D.l := D.Bδ.trans (D.δq.trans D.ql)
theorem xl : D.x < D.l := D.xB.trans D.Bl
theorem sp : 0 < D.s := zero_lt_one.trans D.ws
theorem ip : 0 < D.i := zero_lt_one.trans D.wi
theorem vp : 0 < D.v := zero_lt_one.trans D.wv
theorem dp : 0 < D.d := zero_lt_one.trans D.wd
theorem xp : 0 < D.x := zero_lt_one.trans D.wx
theorem kp : 0 < D.k := zero_lt_one.trans D.wk
theorem np : 0 < D.n := zero_lt_one.trans D.wn
theorem jp' : 0 < D.j := zero_lt_one.trans D.wj

end Order

end
end SPR.N8.Corridor566
