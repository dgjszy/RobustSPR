import SPR.N9.Pole44.Chart

/-!
# Strict comparisons used by the first and last chords
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

theorem ατ : C.α < C.τ :=
  sub_lt_sub_right (C.one.after true false 0 (by decide) (by decide)) _
theorem τr : C.τ < C.r :=
  sub_lt_sub_right (C.one.right 2 (by decide) (by decide)) _
theorem ra : C.r < C.a :=
  sub_lt_sub_right (C.two.left 2 (by decide) (by decide)) _
theorem aρ : C.a < C.ρ :=
  sub_lt_sub_right (C.two.before true true 0 (by decide) (by decide)) _
theorem ρη : C.ρ < C.η :=
  sub_lt_sub_right (C.ok.bands true true false true 0 1 (by decide)) _
theorem ηb : C.η < C.b :=
  sub_lt_sub_right (C.twoH.after false true 1 (by decide) (by decide)) _
theorem bc : C.b < C.c :=
  sub_lt_sub_right (C.twoH.right 3 (by decide) (by decide)) _
theorem cw : C.c < C.w :=
  sub_lt_sub_right (C.three.left 3 (by decide) (by decide)) _
theorem wξ : C.w < C.ξ :=
  sub_lt_sub_right (C.three.before false false 1 (by decide) (by decide)) _
theorem ξπ : C.ξ < C.π :=
  sub_lt_sub_right (C.ok.bands false false true true 1 1 (by decide)) _
theorem πi : C.π < C.i :=
  sub_lt_sub_right (C.ok.order true 1) _
theorem iu : C.i < C.u :=
  sub_lt_sub_right (C.ok.bands true false false false 1 2 (by decide)) _
theorem uv : C.u < C.v :=
  sub_lt_sub_right (C.four.after false false 2 (by decide) (by decide)) _
theorem vd : C.v < C.d :=
  sub_lt_sub_right (C.four.right 5 (by decide) (by decide)) _
theorem dx : C.d < C.x :=
  sub_lt_sub_right (C.five.left 5 (by decide) (by decide)) _
theorem xβ : C.x < C.β :=
  sub_lt_sub_right (C.five.before false true 2 (by decide) (by decide)) _
theorem βk : C.β < C.k :=
  sub_lt_sub_right (C.ok.bands false true true false 2 2 (by decide)) _
theorem ky : C.k < C.y :=
  sub_lt_sub_right (C.fiveH.after true false 2 (by decide) (by decide)) _
theorem yh : C.y < C.h :=
  sub_lt_sub_right (C.fiveH.right 6 (by decide) (by decide)) _
theorem kγ : C.k < C.γ :=
  sub_lt_sub_right (C.ok.order true 2) _
theorem γj : C.γ < C.j :=
  sub_lt_sub_right (C.ok.after true true 2 7 (by decide) (by decide)
    (by decide) (by decide)) _
theorem jm (he : C.row = 7) : C.j < C.m :=
  sub_lt_sub_right (C.penult.left 7 (by decide) he.ge) _
theorem hm : C.h < C.m :=
  sub_lt_sub_right (C.penult.left 6 (by decide) C.rowMin) _
theorem mN : C.m < C.N := by
  rcases lt_or_eq_of_le C.rowMax with h | h
  · have he : C.row = 6 := le_antisymm (Nat.le_of_lt_succ h) C.rowMin
    have hm : C.m < C.γ := sub_lt_sub_right
      (C.penult.before true true 2 (by rw [he]; decide) (by rw [he]; decide)) _
    exact hm.trans (sub_lt_sub_right (C.ok.bands true true false false 2 3 (by decide)) _)
  exact sub_lt_sub_right
    (C.penult.before false false 3 (by rw [h]; decide) (by rw [h]; decide)) _
theorem jδ : C.j < C.δ :=
  sub_lt_sub_right (C.ok.before true true 3 7 (by decide) (by decide)
    (by decide) (by decide)) _
theorem jp : C.j < C.p :=
  sub_lt_sub_right (C.sevenH.left 7 (by decide) (by decide)) _
theorem Nδ : C.N < C.δ :=
  sub_lt_sub_right (C.ok.bands false false true true 3 3 (by decide)) _
theorem δp : C.δ < C.p :=
  sub_lt_sub_right (C.sevenH.after true true 3 (by decide) (by decide)) _
theorem pl : C.p < C.l :=
  sub_lt_sub_right (C.sevenH.right 8 (by decide) (by decide)) _
theorem δn : C.δ < C.n :=
  sub_lt_sub_right (C.ok.order true 3) _
theorem γν : C.γ < C.ν :=
  sub_lt_sub_right (C.ok.bands true true false true 2 3 (by decide)) _
theorem νN : C.ν < C.N :=
  sub_lt_sub_right (C.ok.order false 3) _
theorem ηξ : C.η < C.ξ :=
  sub_lt_sub_right (C.ok.order false 1) _
theorem ξs : C.ξ < C.s :=
  sub_lt_sub_right (C.ok.after false false 1 4 (by decide) (by decide)
    (by decide) (by decide)) _
theorem su : C.s < C.u :=
  sub_lt_sub_right (C.ok.before false false 2 4 (by decide) (by decide)
    (by decide) (by decide)) _
theorem βh : C.β < C.h :=
  sub_lt_sub_right (C.ok.after false true 2 6 (by decide) (by decide)
    (by decide) (by decide)) _
theorem hν : C.h < C.ν :=
  sub_lt_sub_right (C.ok.before false true 3 6 (by decide) (by decide)
    (by decide) (by decide)) _
theorem Nl : C.N < C.l :=
  sub_lt_sub_right (C.ok.after false false 3 8 (by decide) (by decide)
    (by decide) (by decide)) _
theorem hj : C.h < C.j :=
  sub_lt_sub_right (C.ok.mono 6 7 (by decide) (by decide) (by decide)) _
theorem ws : C.w < C.s :=
  sub_lt_sub_right (C.three.right 4 (by decide) (by decide)) _
theorem sv : C.s < C.v :=
  sub_lt_sub_right (C.four.left 4 (by decide) (by decide)) _
theorem rc : C.r < C.c :=
  sub_lt_sub_right (C.ok.mono 2 3 (by decide) (by decide) (by decide)) _
theorem sd : C.s < C.d :=
  sub_lt_sub_right (C.ok.mono 4 5 (by decide) (by decide) (by decide)) _
theorem dh : C.d < C.h :=
  sub_lt_sub_right (C.ok.mono 5 6 (by decide) (by decide) (by decide)) _

theorem τp : 0 < C.τ := C.αp.trans C.ατ
theorem ab : C.a < C.b := C.aρ.trans (C.ρη.trans C.ηb)
theorem xy : C.x < C.y := C.xβ.trans (C.βk.trans C.ky)
theorem mp : C.m < C.p := C.mN.trans (C.Nδ.trans C.δp)
theorem sj : C.s < C.j := C.sd.trans (C.dh.trans C.hj)
theorem rp : 0 < C.r := C.τp.trans C.τr
theorem ρc : C.ρ < C.c := C.ρη.trans (C.ηb.trans C.bc)
theorem πd : C.π < C.d := C.πi.trans (C.iu.trans (C.uv.trans C.vd))
theorem wm : C.w < C.m := C.ws.trans (C.sd.trans (C.dh.trans C.hm))
theorem um : C.u < C.m := C.uv.trans (C.vd.trans (C.dh.trans C.hm))

def fiveLayout : Five.Layout :=
  ⟨C.τ,C.r,C.a,C.c,C.s,C.u,C.v,C.d,C.x,C.y,C.h,C.j,C.p,C.l,C.m,C.τp,C.τr,C.ra,
    C.ab.trans C.bc,C.cw.trans C.ws,C.su,C.uv,C.vd,C.dx,C.xy,C.yh,C.hj,C.jp,
    C.pl,C.hm,C.mp⟩

def bands : Back.Layout :=
  ⟨false,C.τ,C.a,C.b,C.x,C.y,C.r,C.c,C.s,C.d,C.h,C.j,C.l,C.α,C.i,C.k,C.n,
    C.ρ,C.π,C.γ,C.δ,C.η,C.β,C.ν,
    C.αp,C.ατ,C.τr,C.ra,C.aρ,C.ρη,C.ηb,C.bc,C.cw.trans C.ws,C.sd,
    (C.cw.trans (C.wξ.trans C.ξπ)).le,C.πi,(C.iu.trans (C.uv.trans C.vd)).le,
    C.dx,C.xβ,C.βk,C.βh.le,C.kγ,C.γj.le,C.hj,C.jδ.le,
    C.δn,C.γν,(C.νN.trans C.Nl).le,C.jp.trans C.pl,C.ky,
    fun _ => C.yh,by simp⟩
end Chart
end
end SPR.N9.Pole44
