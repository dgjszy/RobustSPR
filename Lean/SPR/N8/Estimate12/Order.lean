import SPR.N8.Estimate12.Frame

/-!
# Strict distances in the frame at η
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem ip : 0 < R.i := H.ξp.trans H.ξi
theorem Ap : 0 < R.A := H.ip.trans H.iA
theorem vp : 0 < R.v := H.Ap.trans H.Av
theorem dp : 0 < R.d := H.vp.trans H.vd
theorem xp : 0 < R.x := H.dp.trans H.dx
theorem hp : 0 < R.h := (H.xp.trans H.x1).trans H.h1
theorem Yp : 0 < R.Y := (H.xp.trans H.x1).trans H.Y1
theorem np : 0 < R.n := H.hp.trans H.hn
theorem jpos : 0 < R.j := H.np.trans H.nj
theorem pp : 0 < R.p := H.jpos.trans H.jp
theorem Np : 0 < R.N := H.pp.trans H.pN
theorem δp : 0 < R.δ := H.Np.trans H.Nδ
theorem qp : 0 < R.q := H.δp.trans H.δq
theorem lp : 0 < R.l := H.qp.trans H.ql
theorem Op : 0 < R.O := H.δp.trans H.δO
theorem iv : R.i < R.v := H.iA.trans H.Av
theorem vx : R.v < R.x := H.vd.trans H.dx
theorem ix : R.i < R.x := H.iv.trans H.vx
theorem v1 : R.v < 1 := H.vx.trans H.x1
theorem i1 : R.i < 1 := H.iv.trans H.v1
theorem ξ1 : R.ξ < 1 := H.ξi.trans H.i1
theorem n1 : 1 < R.n := H.h1.trans H.hn
theorem vn : R.v < R.n := H.v1.trans H.n1
theorem xn : R.x < R.n := H.x1.trans H.n1
theorem vh : R.v < R.h := H.v1.trans H.h1
theorem xh : R.x < R.h := H.x1.trans H.h1
theorem vY : R.v < R.Y := H.v1.trans H.Y1
theorem xY : R.x < R.Y := H.x1.trans H.Y1
theorem vj : R.v < R.j := H.vn.trans H.nj
theorem xj : R.x < R.j := H.xn.trans H.nj
theorem vN : R.v < R.N := (H.vj.trans H.jp).trans H.pN
theorem xN : R.x < R.N := (H.xj.trans H.jp).trans H.pN
theorem vδ : R.v < R.δ := H.vN.trans H.Nδ
theorem xδ : R.x < R.δ := H.xN.trans H.Nδ
theorem vO : R.v < R.O := H.vδ.trans H.δO
theorem xO : R.x < R.O := H.xδ.trans H.δO
theorem vl : R.v < R.l := (H.vδ.trans H.δq).trans H.ql
theorem xl : R.x < R.l := (H.xδ.trans H.δq).trans H.ql
theorem jl : R.j < R.l := (((H.jp.trans H.pN).trans H.Nδ).trans H.δq).trans H.ql
theorem NO : R.N < R.O := H.Nδ.trans H.δO
theorem nδ : R.n < R.δ := ((H.nj.trans H.jp).trans H.pN).trans H.Nδ
theorem nq : R.n < R.q := H.nδ.trans H.δq
theorem vq : R.v < R.q := H.vn.trans H.nq
theorem pδ : R.p < R.δ := H.pN.trans H.Nδ
theorem ξv : R.ξ < R.v := H.ξi.trans H.iv
theorem ξh : R.ξ < R.h := H.ξ1.trans H.h1
theorem ξY : R.ξ < R.Y := H.ξ1.trans H.Y1
theorem ξl : R.ξ < R.l := H.ξv.trans H.vl
theorem ξd : R.ξ < R.d := H.ξv.trans H.vd
theorem ξj : R.ξ < R.j := H.ξv.trans H.vj
theorem ξN : R.ξ < R.N := H.ξv.trans H.vN
theorem ξO : R.ξ < R.O := H.ξv.trans H.vO
theorem ξn : R.ξ < R.n := H.ξ1.trans H.n1
theorem τp : 0 < R.τ := div_pos H.np (mul_pos (mul_pos H.θp H.Np) H.ip)
theorem v1' : 0 < 1 - R.v := sub_pos.mpr H.v1
theorem x1' : 0 < 1 - R.x := sub_pos.mpr H.x1
theorem n1' : 0 < R.n - 1 := sub_pos.mpr H.n1
theorem ξ1' : 0 < 1 - R.ξ := sub_pos.mpr H.ξ1
theorem i1' : 0 < 1 - R.i := sub_pos.mpr H.i1

end Valid

end
end SPR.N8.Estimate12
