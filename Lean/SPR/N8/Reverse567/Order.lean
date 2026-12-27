import SPR.N8.Reverse567.Frame

/-!
# Derived positive intervals in the physical chart
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Layout

variable (B : Layout)

theorem αρ : B.α < B.ρ :=
  ((B.αz.trans B.zr).trans B.ra).trans B.aρ

theorem αa : B.α < B.a :=
  (B.αz.trans B.zr).trans B.ra

theorem αs : B.α < B.s :=
  (B.αz.trans B.zr).trans B.rs

theorem αb : B.α < B.b :=
  ((B.αz.trans B.zc).trans_le B.cπ).trans B.πb

theorem αi : B.α < B.i :=
  (B.αs.trans B.su).trans B.ui

theorem αu : B.α < B.u :=
  B.αs.trans B.su

theorem αv : B.α < B.v :=
  (B.αi.trans B.iA).trans B.Av

theorem zs : B.z < B.s :=
  B.zr.trans B.rs

theorem za : B.z < B.a :=
  B.zr.trans B.ra

theorem zρ : B.z < B.ρ :=
  B.za.trans B.aρ

theorem zη : B.z < B.η :=
  B.zρ.trans B.ρη

theorem zξ : B.z < B.ξ :=
  B.zη.trans B.ηξ

theorem zπ : B.z < B.π :=
  B.zc.trans_le B.cπ

theorem zd : B.z < B.d :=
  B.zc.trans B.cd

theorem zY : B.z < B.Y :=
  ((B.zd.trans B.dx).trans B.xk).trans B.kY

theorem zO : B.z < B.O :=
  ((((B.zd.trans B.dj).trans B.jp).trans B.pN).trans B.Nδ).trans B.δO

theorem zk : B.z < B.k :=
  (B.zd.trans B.dx).trans B.xk

theorem zA : B.z < B.A :=
  ((B.zs.trans B.su).trans B.ui).trans B.iA

theorem zN : B.z < B.N :=
  ((B.zd.trans B.dj).trans B.jp).trans B.pN

theorem zn : B.z < B.n :=
  B.zh.trans_le B.hn

theorem zi : B.z < B.i :=
  (B.zs.trans B.su).trans B.ui

theorem zj : B.z < B.j :=
  B.zd.trans B.dj

theorem zl : B.z < B.l :=
  B.zh.trans B.hl

theorem zq : B.z < B.q :=
  (B.zN.trans B.Nδ).trans B.δq

theorem zδ : B.z < B.δ :=
  B.zN.trans B.Nδ

theorem zγ : B.z < B.γ :=
  B.zY.trans B.Yγ

theorem aη : B.a < B.η :=
  B.aρ.trans B.ρη

theorem aξ : B.a < B.ξ :=
  B.aη.trans B.ηξ

theorem aπ : B.a < B.π :=
  B.ac.trans_le B.cπ

theorem ab : B.a < B.b :=
  B.aπ.trans B.πb

theorem as : B.a < B.s :=
  B.ac.trans B.cs

theorem ai : B.a < B.i :=
  (B.as.trans B.su).trans B.ui

theorem aA : B.a < B.A :=
  B.ai.trans B.iA

theorem ad : B.a < B.d :=
  B.ac.trans B.cd

theorem ak : B.a < B.k :=
  (B.ad.trans B.dx).trans B.xk

theorem an : B.a < B.n :=
  (B.as.trans B.sh).trans_le B.hn

theorem aY : B.a < B.Y :=
  B.ak.trans B.kY

theorem aO : B.a < B.O :=
  ((((B.ad.trans B.dj).trans B.jp).trans B.pN).trans B.Nδ).trans B.δO

theorem aγ : B.a < B.γ :=
  B.aY.trans B.Yγ

theorem aN : B.a < B.N :=
  ((B.ad.trans B.dj).trans B.jp).trans B.pN

theorem aj : B.a < B.j :=
  B.ad.trans B.dj

theorem al : B.a < B.l :=
  (B.as.trans B.sh).trans B.hl

theorem ah : B.a < B.h :=
  B.as.trans B.sh

theorem ρπ : B.ρ < B.π :=
  B.ρη.trans (B.ηξ.trans B.ξπ)

theorem ρi : B.ρ < B.i :=
  ((B.ρc.trans_lt B.cs).trans B.su).trans B.ui

theorem ρY : B.ρ < B.Y :=
  (((B.ρc.trans_lt B.cd).trans B.dx).trans B.xk).trans B.kY

theorem ρO : B.ρ < B.O :=
  (((((B.ρc.trans_lt B.cd).trans B.dj).trans B.jp).trans B.pN).trans B.Nδ).trans B.δO

theorem ρs : B.ρ < B.s :=
  B.ρc.trans_lt B.cs

theorem ρb : B.ρ < B.b :=
  B.ρπ.trans B.πb

theorem ηk : B.η < B.k :=
  ((B.ηξ.trans B.ξπ).trans B.πb).trans
    ((((((B.bs.trans B.su).trans B.ui).trans B.iA).trans B.Av).trans B.vd).trans (B.dx.trans B.xk))

theorem ηA : B.η < B.A :=
  (((((B.ηξ.trans B.ξπ).trans B.πb).trans B.bs).trans B.su).trans B.ui).trans B.iA

theorem ξk : B.ξ < B.k :=
  (B.ξπ.trans B.πb).trans
    ((((((B.bs.trans B.su).trans B.ui).trans B.iA).trans B.Av).trans B.vd).trans (B.dx.trans B.xk))

theorem ξA : B.ξ < B.A :=
  ((((B.ξπ.trans B.πb).trans B.bs).trans B.su).trans B.ui).trans B.iA

theorem ξn : B.ξ < B.n :=
  (B.ξk.trans_le B.kh).trans_le B.hn

theorem ξN : B.ξ < B.N :=
  (((B.ξn.trans B.ny).trans B.yj).trans B.jp).trans B.pN

theorem ξs : B.ξ < B.s :=
  (B.ξπ.trans B.πb).trans B.bs

theorem ξb : B.ξ < B.b :=
  B.ξπ.trans B.πb

theorem ξu : B.ξ < B.u :=
  B.ξs.trans B.su

theorem ξi : B.ξ < B.i :=
  B.ξu.trans B.ui

theorem πi : B.π < B.i :=
  ((B.πb.trans B.bs).trans B.su).trans B.ui

theorem πY : B.π < B.Y :=
  (((((B.πi.trans B.iA).trans B.Av).trans B.vd).trans B.dx).trans B.xk).trans B.kY

theorem πO : B.π < B.O :=
  (((B.πi.trans B.iA).trans B.Av).trans B.vd).trans
    (((B.dj.trans B.jp).trans B.pN).trans (B.Nδ.trans B.δO))

theorem πs : B.π < B.s :=
  B.πb.trans B.bs

theorem πk : B.π < B.k :=
  ((((B.πi.trans B.iA).trans B.Av).trans B.vd).trans B.dx).trans B.xk

theorem rc : B.r < B.c :=
  B.ra.trans B.ac

theorem rb : B.r < B.b :=
  B.ra.trans B.ab

theorem ru : B.r < B.u :=
  B.rs.trans B.su

theorem rv : B.r < B.v :=
  (B.ra.trans B.aA).trans B.Av

theorem rd : B.r < B.d :=
  B.ra.trans B.ad

theorem ri : B.r < B.i :=
  B.ra.trans B.ai

theorem bd : B.b < B.d :=
  ((((B.bs.trans B.su).trans B.ui).trans B.iA).trans B.Av).trans B.vd

theorem bi : B.b < B.i :=
  (B.bs.trans B.su).trans B.ui

theorem bA : B.b < B.A :=
  B.bi.trans B.iA

theorem bY : B.b < B.Y :=
  ((B.bd.trans B.dx).trans B.xk).trans B.kY

theorem bN : B.b < B.N :=
  ((B.bd.trans B.dj).trans B.jp).trans B.pN

theorem bO : B.b < B.O :=
  (B.bN.trans B.Nδ).trans B.δO

theorem bj : B.b < B.j :=
  B.bd.trans B.dj

theorem bh : B.b < B.h :=
  B.bs.trans B.sh

theorem bl : B.b < B.l :=
  B.bh.trans B.hl

theorem bγ : B.b < B.γ :=
  B.bY.trans B.Yγ

theorem bδ : B.b < B.δ :=
  B.bN.trans B.Nδ

theorem sd : B.s < B.d :=
  (((B.su.trans B.ui).trans B.iA).trans B.Av).trans B.vd

theorem sj : B.s < B.j :=
  B.sd.trans B.dj

theorem sN : B.s < B.N :=
  (B.sj.trans B.jp).trans B.pN

theorem sY : B.s < B.Y :=
  ((B.sd.trans B.dx).trans B.xk).trans B.kY

theorem sO : B.s < B.O :=
  (B.sN.trans B.Nδ).trans B.δO

theorem sl : B.s < B.l :=
  B.sh.trans B.hl

theorem sk : B.s < B.k :=
  (B.sd.trans B.dx).trans B.xk

theorem si : B.s < B.i :=
  B.su.trans B.ui

theorem sA : B.s < B.A :=
  B.si.trans B.iA

theorem sγ : B.s < B.γ :=
  B.sY.trans B.Yγ

theorem sδ : B.s < B.δ :=
  B.sN.trans B.Nδ

theorem ud : B.u < B.d :=
  ((B.ui.trans B.iA).trans B.Av).trans B.vd

theorem uh : B.u < B.h :=
  ((B.ud.trans B.dx).trans B.xk).trans_le B.kh

theorem uY : B.u < B.Y :=
  ((B.ud.trans B.dx).trans B.xk).trans B.kY

theorem uj : B.u < B.j :=
  B.ud.trans B.dj

theorem ul : B.u < B.l :=
  B.uh.trans B.hl

theorem uN : B.u < B.N :=
  (B.uj.trans B.jp).trans B.pN

theorem uO : B.u < B.O :=
  (B.uN.trans B.Nδ).trans B.δO

theorem uA : B.u < B.A :=
  B.ui.trans B.iA

theorem vY : B.v < B.Y :=
  ((B.vd.trans B.dx).trans B.xk).trans B.kY

theorem vj : B.v < B.j :=
  B.vd.trans B.dj

theorem vN : B.v < B.N :=
  (B.vj.trans B.jp).trans B.pN

theorem vh : B.v < B.h :=
  ((B.vd.trans B.dx).trans B.xk).trans_le B.kh

theorem vl : B.v < B.l :=
  B.vh.trans B.hl

theorem vO : B.v < B.O :=
  (B.vN.trans B.Nδ).trans B.δO

theorem iY : B.i < B.Y :=
  (B.iA.trans B.Av).trans B.vY

theorem iγ : B.i < B.γ :=
  B.iY.trans B.Yγ

theorem iδ : B.i < B.δ :=
  ((B.iA.trans B.Av).trans B.vN).trans B.Nδ

theorem iN : B.i < B.N :=
  (B.iA.trans B.Av).trans B.vN

theorem ik : B.i < B.k :=
  (((B.iA.trans B.Av).trans B.vd).trans B.dx).trans B.xk

theorem i_n : B.i < B.n :=
  B.iγ.trans B.γn

theorem iO : B.i < B.O :=
  B.iδ.trans B.δO

theorem dY : B.d < B.Y :=
  (B.dx.trans B.xk).trans B.kY

theorem dh : B.d < B.h :=
  (B.dx.trans B.xk).trans_le B.kh

theorem hj : B.h < B.j :=
  (B.hn.trans_lt B.ny).trans B.yj

theorem jN : B.j < B.N :=
  B.jp.trans B.pN

theorem jO : B.j < B.O :=
  (B.jN.trans B.Nδ).trans B.δO

theorem jl : B.j < B.l :=
  ((B.jN.trans B.Nδ).trans B.δq).trans B.ql

theorem nN : B.n < B.N :=
  (B.ny.trans B.yj).trans B.jN

theorem kN : B.k < B.N :=
  (B.kh.trans B.hn).trans_lt B.nN

theorem kγ : B.k < B.γ :=
  B.kY.trans B.Yγ

theorem kO : B.k < B.O :=
  (B.kh.trans_lt B.hj).trans B.jO

theorem Yδ : B.Y < B.δ :=
  ((B.Yγ.trans B.γn).trans B.nN).trans B.Nδ

theorem YO : B.Y < B.O :=
  B.Yδ.trans B.δO

theorem γδ : B.γ < B.δ :=
  (B.γn.trans B.nN).trans B.Nδ

theorem γO : B.γ < B.O :=
  B.γδ.trans B.δO

theorem ξY : B.ξ < B.Y :=
  B.ξπ.trans B.πY

theorem cY : B.c < B.Y :=
  B.cπ.trans_lt B.πY

theorem cN : B.c < B.N :=
  B.cs.trans B.sN

theorem cb : B.c < B.b :=
  B.cπ.trans_lt B.πb

theorem cv : B.c < B.v :=
  (B.cs.trans B.sA).trans B.Av

theorem cq : B.c < B.q :=
  (B.cs.trans B.sδ).trans B.δq

theorem ck : B.c < B.k :=
  B.cπ.trans_lt B.πk

theorem ci : B.c < B.i :=
  B.cπ.trans_lt B.πi

theorem cn : B.c < B.n :=
  B.ci.trans B.i_n

theorem cA : B.c < B.A :=
  B.cs.trans B.sA

theorem ρξ : B.ρ < B.ξ :=
  B.ρη.trans B.ηξ

theorem ρA : B.ρ < B.A :=
  B.ρη.trans B.ηA

theorem ρk : B.ρ < B.k :=
  B.ρη.trans B.ηk

theorem ρn : B.ρ < B.n :=
  B.ρc.trans_lt B.cn

theorem ρN : B.ρ < B.N :=
  B.ρc.trans_lt B.cN

theorem ρd : B.ρ < B.d :=
  B.ρc.trans_lt B.cd

theorem ρj : B.ρ < B.j :=
  B.ρs.trans B.sj

theorem ξd : B.ξ < B.d :=
  B.ξs.trans B.sd

theorem ξj : B.ξ < B.j :=
  B.ξs.trans B.sj

theorem ηn : B.η < B.n :=
  B.ηξ.trans B.ξn

theorem ηY : B.η < B.Y :=
  B.ηξ.trans B.ξY

theorem ηπ : B.η < B.π :=
  B.ηξ.trans B.ξπ

theorem ξγ : B.ξ < B.γ :=
  B.ξk.trans B.kγ

theorem ξO : B.ξ < B.O :=
  B.ξπ.trans B.πO

theorem ξδ : B.ξ < B.δ :=
  B.ξN.trans B.Nδ

end Layout

end
end SPR.N8.Reverse567
