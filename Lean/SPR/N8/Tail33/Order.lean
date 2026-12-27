import SPR.N8.Tail33.Frame

/-!
# Positive factors at the five normalized nodes
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Ap : 0 < R.A := H.ip.trans H.iA
theorem vp : 0 < R.v := H.Ap.trans H.Av
theorem dp : 0 < R.d := H.vp.trans H.vd
theorem iv : R.i < R.v := H.iA.trans H.Av
theorem v1 : R.v < 1 := H.vd.trans H.d1
theorem A1 : R.A < 1 := H.Av.trans H.v1
theorem i1 : R.i < 1 := H.iA.trans H.A1
theorem kp : 0 < R.k := one_pos.trans H.k1
theorem h1 : 1 < R.h := H.k1.trans H.kh
theorem hp : 0 < R.h := one_pos.trans H.h1
theorem Y1 : 1 < R.Y := H.k1.trans H.kY
theorem Yp : 0 < R.Y := one_pos.trans H.Y1
theorem γ1 : 1 < R.γ := H.Y1.trans H.Yg
theorem γp : 0 < R.γ := one_pos.trans H.γ1
theorem n1 : 1 < R.n := H.h1.trans H.hn
theorem np : 0 < R.n := one_pos.trans H.n1
theorem y1 : 1 < R.y := H.n1.trans H.ny
theorem yp : 0 < R.y := one_pos.trans H.y1
theorem j1 : 1 < R.j := H.y1.trans H.yj
theorem jpos : 0 < R.j := one_pos.trans H.j1
theorem p1 : 1 < R.p := H.j1.trans H.jp
theorem pp : 0 < R.p := one_pos.trans H.p1
theorem N1 : 1 < R.N := H.p1.trans H.pN
theorem Np : 0 < R.N := one_pos.trans H.N1
theorem δ1 : 1 < R.δ := H.N1.trans H.Nd
theorem δp : 0 < R.δ := one_pos.trans H.δ1
theorem q1 : 1 < R.q := H.δ1.trans H.dq
theorem qp : 0 < R.q := one_pos.trans H.q1
theorem l1 : 1 < R.l := H.q1.trans H.ql
theorem lp : 0 < R.l := one_pos.trans H.l1
theorem O1 : 1 < R.O := H.δ1.trans H.dO
theorem Op : 0 < R.O := one_pos.trans H.O1

theorem hpt : R.h < R.p := H.hn.trans (H.ny.trans (H.yj.trans H.jp))
theorem npt : R.n < R.p := H.ny.trans (H.yj.trans H.jp)
theorem γpt : R.γ < R.p := H.gn.trans H.npt
theorem kn' : R.k < R.n := H.kh.trans H.hn
theorem kn : R.k < R.n := H.kh.trans H.hn
theorem kγ : R.k < R.γ := H.kY.trans H.Yg
theorem nN : R.n < R.N := H.ny.trans (H.yj.trans (H.jp.trans H.pN))
theorem nδ : R.n < R.δ := H.nN.trans H.Nd
theorem nO : R.n < R.O := H.nδ.trans H.dO
theorem nq : R.n < R.q := H.nδ.trans H.dq
theorem nl : R.n < R.l := H.nq.trans H.ql
theorem jN : R.j < R.N := H.jp.trans H.pN
theorem jl : R.j < R.l := H.jN.trans (H.Nd.trans (H.dq.trans H.ql))
theorem yN : R.y < R.N := H.yj.trans H.jN
theorem yδ : R.y < R.δ := H.yN.trans H.Nd
theorem yO : R.y < R.O := H.yδ.trans H.dO
theorem yl : R.y < R.l := H.yj.trans H.jl
theorem pδ : R.p < R.δ := H.pN.trans H.Nd
theorem pq : R.p < R.q := H.pδ.trans H.dq
theorem pl : R.p < R.l := H.pq.trans H.ql
theorem γy : R.γ < R.y := H.gn.trans H.ny
theorem γq : R.γ < R.q := H.gn.trans H.nq
theorem γδ : R.γ < R.δ := H.gn.trans H.nδ
theorem Yδ : R.Y < R.δ := H.Yg.trans H.γδ
theorem YO : R.Y < R.O := H.Yδ.trans H.dO
theorem ky : R.k < R.y := H.kn.trans H.ny
theorem hq : R.h < R.q := H.hn.trans H.nq
theorem hj : R.h < R.j := H.hn.trans (H.ny.trans H.yj)
theorem hy : R.h < R.y := H.hn.trans H.ny

theorem Ak : R.A < R.k := H.A1.trans H.k1
theorem An : R.A < R.n := H.A1.trans H.n1
theorem iδ : R.i < R.δ := H.i1.trans H.δ1
theorem iγ : R.i < R.γ := H.i1.trans H.γ1
theorem Ay : R.A < R.y := H.A1.trans H.y1
theorem Aq : R.A < R.q := H.A1.trans H.q1
theorem Apt : R.A < R.p := H.A1.trans H.p1
theorem vY : R.v < R.Y := H.v1.trans H.Y1
theorem vN : R.v < R.N := H.v1.trans H.N1
theorem vO : R.v < R.O := H.v1.trans H.O1
theorem vh : R.v < R.h := H.v1.trans H.h1
theorem vl : R.v < R.l := H.v1.trans H.l1

theorem mp : 0 < R.m := sub_pos.mpr H.v1
theorem m1 : R.m < 1 := sub_lt_self _ H.vp
theorem zp : 0 < R.z := sub_pos.mpr H.n1
theorem Cp : 0 < R.C := sub_pos.mpr H.δ1
theorem Dp : 0 < R.D := sub_pos.mpr H.nδ
theorem Hp : 0 < R.H := sub_pos.mpr H.i1
theorem gp : 0 < R.g := sub_pos.mpr H.hn
theorem Pp : 0 < R.P := sub_pos.mpr H.npt
theorem Qp : 0 < R.Q := sub_pos.mpr H.nq
theorem Kp : 0 < R.K := sub_pos.mpr H.Ak
theorem sp : 0 < R.s := div_pos H.mp (add_pos H.np H.mp)

end Valid

end
end SPR.N8.Tail33
