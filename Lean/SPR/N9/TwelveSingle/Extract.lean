import SPR.N9.Twelve.Bound
import SPR.N9.Pole44.Peaks

/-!
# Three true upper contacts in the row-six case
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem at_six (hs : C.row = 6) : (C.S true true).eval C.m = 0 := by
  rw [S,m,Origin.moved]
  exact C.penult.zero _ _ (by rw [hs]; decide) (by rw [hs]; decide)

theorem mγ (hs : C.row = 6) : C.m < C.γ :=
  sub_lt_sub_right (C.penult.before true true 2 (by rw [hs]; decide) (by rw [hs]; decide)) _

def capture (hs : C.row = 6) (L : Twin.Pair) : Twelve.Frame :=
  ⟨C.τ,C.a,C.b,C.x,C.m,C.y,C.r,C.s,C.h,C.l,C.c,C.d,C.j,C.α,C.i,C.k,C.n,C.ρ,C.π,C.γ,C.δ,
    C.η,C.β,C.ν,C.gain false,C.gain true,L,C.gp _,C.gp _,C.αp,C.ατ,C.τr,C.ra,C.aρ,C.ρη,
    C.ηb,C.bc,C.cw.trans (C.wξ.trans C.ξπ),C.πi,C.iu.trans (C.uv.trans C.vd),C.dx,C.xβ,
    C.βk,C.kγ,C.γν,C.νN.trans C.Nδ,C.δn,C.cw.trans C.ws,C.sd,C.βh,C.hν,C.hm,
    (C.mγ hs).trans C.γj,C.jδ,C.δp.trans C.pl,C.ky,C.yh.trans C.hm⟩

theorem peel (hs : C.row = 6) :
    ∃ L : Twin.Pair, ∀ t, (C.S true true).eval t = C.scale true * (C.capture hs L).P t := by
  have hb := C.bc.trans (C.cw.trans C.wm)
  obtain ⟨L,h⟩ := Twelve.three (C.ray true) (C.sheet true true).degree
    ((C.top true true).trans_gt (C.sp _)) (C.rp.trans C.ra) C.ab hb
    C.at_a C.at_b (C.at_six hs)
  refine ⟨L,fun t => ?_⟩
  rw [h,C.top]
  rfl

end
end SPR.N9.Pole44.Chart
