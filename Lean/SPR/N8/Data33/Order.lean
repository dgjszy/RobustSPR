import SPR.N8.Data33.Scene

/-!
# Strict chains used by the two gain comparisons
-/

namespace SPR.N8.Data33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem rp : 0 < B.r := H.z0.trans_lt H.zr
theorem ap : 0 < B.a := H.rp.trans H.ra
theorem ρp : 0 < B.ρ := H.ap.trans H.ar
theorem bp : 0 < B.b := H.ap.trans H.ab
theorem ηp : 0 < B.η := (H.ρp).trans H.re
theorem cpos : 0 < B.c := (H.ρp).trans H.rc
theorem ξp : 0 < B.ξ := (H.ηp).trans H.ex
theorem πp : 0 < B.π := (H.ξp).trans H.xp
theorem sp : 0 < B.s := H.cpos.trans H.cs
theorem wp : 0 < B.w := H.sp.trans H.sw
theorem ip : 0 < B.i := (H.πp).trans H.pi
theorem Ap : 0 < B.A := H.ip.trans H.iA
theorem vp : 0 < B.v := H.Ap.trans H.Av
theorem dp : 0 < B.d := H.vp.trans H.vd
theorem xpos : 0 < B.x := H.dp.trans H.dx
theorem kp : 0 < B.k := H.xpos.trans H.xk
theorem hp : 0 < B.h := H.kp.trans H.kh
theorem Yp : 0 < B.Y := H.kp.trans H.kY
theorem γp : 0 < B.γ := H.Yp.trans H.Yg
theorem np : 0 < B.n := (H.γp).trans H.gn
theorem yp : 0 < B.y := H.np.trans H.ny
theorem jpos : 0 < B.j := H.yp.trans H.yj
theorem pp : 0 < B.p := H.jpos.trans H.jp
theorem Np : 0 < B.N := H.pp.trans H.pN
theorem δp : 0 < B.δ := H.Np.trans H.Nd
theorem qp : 0 < B.q := (H.δp).trans H.dq
theorem lp : 0 < B.l := H.qp.trans H.ql
theorem Op : 0 < B.O := (H.δp).trans H.dO

theorem za : B.z < B.a := H.zr.trans H.ra
theorem zρ : B.z < B.ρ := H.za.trans H.ar
theorem zη : B.z < B.η := H.zρ.trans H.re
theorem zξ : B.z < B.ξ := H.zη.trans H.ex
theorem aη : B.a < B.η := H.ar.trans H.re
theorem ac : B.a < B.c := H.ar.trans H.rc
theorem aξ : B.a < B.ξ := H.aη.trans H.ex
theorem aπ : B.a < B.π := H.ac.trans H.cp
theorem ρπ : B.ρ < B.π := H.rc.trans H.cp
theorem rξ : B.r < B.ξ := H.ra.trans H.aξ
theorem rπ : B.r < B.π := H.ra.trans H.aπ
theorem rs : B.r < B.s := H.rξ.trans H.xs
theorem ξw : B.ξ < B.w := H.xs.trans H.sw
theorem cw : B.c < B.w := H.cs.trans H.sw
theorem si : B.s < B.i := H.sw.trans H.wi
theorem ci : B.c < B.i := H.cp.trans H.pi
theorem ξi : B.ξ < B.i := H.xp.trans H.pi
theorem ηi : B.η < B.i := H.ex.trans H.ξi
theorem ρi : B.ρ < B.i := H.re.trans H.ηi
theorem iv : B.i < B.v := H.iA.trans H.Av
theorem vx : B.v < B.x := H.vd.trans H.dx
theorem ix : B.i < B.x := H.iv.trans H.vx
theorem Ax : B.A < B.x := H.Av.trans H.vx
theorem ik : B.i < B.k := H.ix.trans H.xk
theorem Ak : B.A < B.k := H.Ax.trans H.xk
theorem kn : B.k < B.n := H.kh.trans H.hn
theorem iY : B.i < B.Y := H.ik.trans H.kY
theorem An : B.A < B.n := H.Ak.trans H.kn
theorem xY : B.x < B.Y := H.xk.trans H.kY
theorem xn : B.x < B.n := H.xk.trans H.kn
theorem xh : B.x < B.h := H.xk.trans H.kh
theorem jN : B.j < B.N := H.jp.trans H.pN
theorem jl : B.j < B.l := H.jN.trans (H.Nd.trans (H.dq.trans H.ql))
theorem nN : B.n < B.N := H.ny.trans (H.yj.trans H.jN)
theorem nl : B.n < B.l := H.ny.trans (H.yj.trans H.jl)
theorem nδ : B.n < B.δ := H.nN.trans H.Nd
theorem NO : B.N < B.O := H.Nd.trans H.dO
theorem iO : B.i < B.O := H.iA.trans (H.An.trans (H.nN.trans H.NO))
theorem nO : B.n < B.O := H.nN.trans H.NO
theorem dy : B.d < B.y := H.dx.trans (H.xn.trans H.ny)
theorem dl : B.d < B.l := H.dx.trans (H.xn.trans H.nl)
theorem dh : B.d < B.h := H.dx.trans H.xh
theorem xj : B.x < B.j := H.xn.trans (H.ny.trans H.yj)
theorem yN : B.y < B.N := H.yj.trans H.jN

end Valid

end
end SPR.N8.Data33
