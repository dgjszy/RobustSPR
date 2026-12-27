import SPR.N9.Coda.Frame

/-!
# The true last contact puts the fourth lower root above the weak one
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame
variable (L : Frame)
private theorem wπ : L.w < L.π :=
  L.middle.before false true 1 (by decide) (by decide)

/-- The position w plays no role in the peak. It remains in the prefix. -/
def layout : SPR.N8.Bridge112.Positions := by
  refine ⟨⟨false,L.τ,L.a,L.b,L.x,L.y,L.r,L.c,L.s,L.d,L.h,L.j,L.l,
    L.α,L.i,L.k,L.n,L.ρ,L.π,L.γ,L.δ,L.η,L.B,L.N,
    L.ok.zpos _ _ _,L.first.after _ _ _ (by decide) (by decide),
    L.first.right 1 (by decide) (by decide),L.low.left 1 (by decide) (by decide),
    L.low.before false true 0 (by decide) (by decide),
    L.ok.bands false true true false 0 0 (by decide),
    L.high.after true false 0 (by decide) (by decide),L.high.right 2 (by decide) (by decide),
    L.ok.mono 2 3 (by decide) (by decide) (by decide),
    L.ok.mono 3 4 (by decide) (by decide) (by decide),
    (L.ok.before false true 1 2 (by decide) (by decide) (by decide) (by decide)).le,
    L.ok.order false 1,
    (L.ok.after false false 1 4 (by decide) (by decide) (by decide) (by decide)).le,
    L.left.left 4 (by decide) (by decide),L.left.before true false 1 (by decide) (by decide),
    L.ok.bands true false false false 1 2 (by decide),
    (L.ok.after true false 1 5 (by decide) (by decide) (by decide) (by decide)).le,
    L.ok.order false 2,
    (L.ok.after false true 2 6 (by decide) (by decide) (by decide) (by decide)).le,
    L.ok.mono 5 6 (by decide) (by decide) (by decide),
    (L.ok.before false true 3 6 (by decide) (by decide) (by decide) (by decide)).le,
    L.ok.order false 3,L.ok.bands false true true false 2 2 (by decide),
    (L.ok.after true false 2 7 (by decide) (by decide) (by decide) (by decide)).le,
    L.ok.mono 6 7 (by decide) (by decide) (by decide),
    L.right.after false false 2 (by decide) (by decide),?_,?_⟩,
    L.w,L.middle.left 2 (by decide) (by decide),L.middle.right 3 (by decide) (by decide),
    L.wπ,L.gain * L.H.coeff 4,mul_pos L.gp (L.ok.top _ _)⟩
  · exact fun _ => L.right.right 5 (by decide) (by decide)
  · intro h
    contradiction

theorem lz : L.l < L.z := L.ok.mono 7 8 (by decide) (by decide) (by decide)
theorem nz : L.n < L.z := L.ok.after false false 3 8 (by decide) (by decide)
  (by decide) (by decide)
theorem lp : L.l < L.p := L.last.left 7 (by decide) (by decide)
theorem pn : L.p < L.n := L.last.before false false 3 (by decide) (by decide)
theorem po : L.p < L.o := L.last.before true true 3 (by decide) (by decide) |>.trans
    (L.ok.order true 3)
theorem τa : L.τ < L.a := L.layout.head.trans L.layout.ra
theorem ab : L.a < L.b := L.layout.ab
theorem bx : L.b < L.x := L.layout.bx
theorem xy : L.x < L.y := L.layout.xz
theorem yh : L.y < L.h := L.layout.zz rfl
theorem ju : L.j < L.u := L.near.left 6 (by decide) (by decide)
theorem vl : L.v < L.l := L.far.right 7 (by decide) (by decide)
theorem uv : L.u < L.v :=
  (L.near.before false true 3 (by decide) (by decide)).trans
    (L.far.after false true 3 (by decide) (by decide))

end Frame
end
end SPR.N9.Coda
