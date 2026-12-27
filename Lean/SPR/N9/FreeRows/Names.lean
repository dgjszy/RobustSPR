import SPR.N9.FreeRate.Tail
import SPR.N9.FreePin.Tangency

/-!
# The common origin and unit for all five late contacts
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

abbrev r := V.coord V.C.r
abbrev c := V.coord V.C.c
abbrev s := V.coord V.C.s
abbrev d := V.coord V.C.d
abbrev j := V.coord V.C.j
abbrev l := V.coord V.C.l
abbrev α := V.coord V.C.α
abbrev i := V.coord V.C.i
abbrev Y := V.coord V.C.Y
abbrev O := V.coord V.C.O
abbrev ρ := V.coord V.C.ρ
abbrev π := V.coord V.C.π
abbrev γ := V.coord V.C.γ
abbrev δ := V.coord V.C.δ
abbrev u := V.coord V.C.u
abbrev p := V.coord V.C.p
abbrev q := V.coord V.C.q

theorem ξ0 : V.ξ ≤ 0 := (V.mono.monotone V.left).trans_eq V.at_w
theorem i0 : 0 ≤ V.i := V.at_w.symm.trans_le (V.mono.monotone V.right)
theorem αr : V.α < V.r := V.mono (V.C.αz.trans V.C.zr)
theorem rρ : V.r < V.ρ := V.mono (V.C.ra.trans V.C.aρ)
theorem ρη : V.ρ < V.η := V.mono V.C.ρη
theorem ηξ : V.η < V.ξ := V.mono V.C.ηξ
theorem ωα : V.ω < V.α := V.mono V.C.ωα
theorem τω : -V.τ < V.ω := by
  change -(V.unit * V.w) < V.unit * (V.C.ω - V.w)
  linarith only [mul_pos V.up V.C.origin]
theorem ξπ : V.ξ < V.π := V.mono V.C.ξπ
theorem πi : V.π < V.i := V.mono V.C.πi
theorem iA : V.i < V.A := V.mono V.C.iK
theorem vd : V.v < V.d := V.mono V.C.vd
theorem d1 : V.d < 1 := (V.mono V.C.dx).trans_eq V.at_x
theorem kY : V.k < V.Y := V.mono V.C.kY
theorem Yγ : V.Y < V.γ := V.mono V.C.Yγ
theorem γn : V.γ < V.n := V.mono V.C.γn
theorem yj : V.y < V.j := V.mono V.C.yj
theorem jp : V.j < V.p := V.mono V.C.jp
theorem pN : V.p < V.N := V.mono V.C.pN
theorem Nδ : V.N < V.δ := V.mono V.C.Nδ
theorem δq : V.δ < V.q := V.mono V.C.δq
theorem ql : V.q < V.l := V.mono V.C.ql
theorem δO : V.δ < V.O := V.mono V.C.δO
theorem rc : V.r < V.c :=
  V.mono (sub_lt_sub_right (V.C.ok.mono 2 3 (by decide) (by decide) (by decide)) _)
theorem cs : V.c < V.s :=
  V.mono (sub_lt_sub_right (V.C.ok.mono 3 4 (by decide) (by decide) (by decide)) _)
theorem ξs : V.ξ < V.s :=
  V.mono (sub_lt_sub_right (V.C.ok.after false false 1 4
    (by decide) (by decide) (by decide) (by decide)) _)
theorem su : V.s < V.u := V.mono V.C.su
theorem ui : V.u < V.i := V.mono V.C.ui
theorem vp : 0 < V.v := V.Ap.trans V.Av
theorem hp : 0 < V.h := one_pos.trans (V.oneK.trans V.kh)
theorem Yp : 0 < V.Y := one_pos.trans (V.oneK.trans V.kY)
theorem pp : 0 < V.p := V.y_pos.trans (V.yj.trans V.jp)
theorem Np : 0 < V.N := V.pp.trans V.pN
theorem dp : 0 < V.d := V.vp.trans V.vd
theorem jpos : 0 < V.j := V.y_pos.trans V.yj
theorem lp : 0 < V.l := V.Np.trans (V.Nδ.trans (V.δq.trans V.ql))
theorem Op : 0 < V.O := V.Np.trans (V.Nδ.trans V.δO)
theorem τp : 0 < V.τ := V.pair_τ ▸ V.pair.tp


end SPR.N9.FreeRate.View
end
