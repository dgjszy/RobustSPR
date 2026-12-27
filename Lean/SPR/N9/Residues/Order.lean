import SPR.N9.Residues.Row

/-!
# The physical chain with the two free weak roots outside the list
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem rp : 0 < L.r := L.ok.wpos 1 (by decide) (by decide)
theorem αp : 0 < L.α := L.ok.zpos false false 0
theorem ap : 0 < L.a := L.a₀.pos
theorem bp : 0 < L.b := L.b₀.pos
theorem up : 0 < L.u := L.u₀.pos
theorem vp : 0 < L.v := L.v₀.pos
theorem fp : 0 < L.f := L.f₀.pos
theorem gp : 0 < L.g := L.g₀.pos
theorem wp : 0 < L.w := L.w₀.pos
theorem yp : 0 < L.y := L.y₀.pos
theorem mp : 0 < L.m := L.m₀.pos
theorem qp : 0 < L.q := L.q₀.pos

theorem ra : L.r < L.a :=
  L.a₀.left 1 (by decide) (by decide)
theorem aρ : L.a < L.ρ :=
  L.a₀.before false true 0 (by decide) (by decide)
theorem ρη : L.ρ < L.η :=
  L.ok.bands false true true false 0 0 (by decide)
theorem ηb : L.η < L.b :=
  L.b₀.after true false 0 (by decide) (by decide)
theorem bc : L.b < L.c :=
  L.b₀.right 2 (by decide) (by decide)
theorem cu : L.c < L.u :=
  L.u₀.left 2 (by decide) (by decide)
theorem uξ : L.u < L.ξ :=
  L.u₀.before true true 0 (by decide) (by decide)
theorem ξπ : L.ξ < L.π :=
  L.ok.bands true true false true 0 1 (by decide)
theorem πi : L.π < L.i :=
  L.ok.order false 1
theorem iA : L.i < L.A :=
  L.ok.bands false false true true 1 1 (by decide)
theorem Av : L.A < L.v :=
  L.v₀.after true true 1 (by decide) (by decide)
theorem vd : L.v < L.d :=
  L.v₀.right 4 (by decide) (by decide)
theorem df : L.d < L.f :=
  L.f₀.left 4 (by decide) (by decide)
theorem fB : L.f < L.B :=
  L.f₀.before true false 1 (by decide) (by decide)
theorem Bk : L.B < L.k :=
  L.ok.bands true false false false 1 2 (by decide)
theorem kg : L.k < L.g :=
  L.g₀.after false false 2 (by decide) (by decide)
theorem gh : L.g < L.h :=
  L.g₀.right 5 (by decide) (by decide)
theorem hw : L.h < L.w :=
  L.w₀.left 5 (by decide) (by decide)
theorem wγ : L.w < L.γ :=
  L.w₀.before false true 2 (by decide) (by decide)
theorem γL₃ : L.γ < L.L₃ :=
  L.ok.bands false true true false 2 2 (by decide)
theorem L₃N : L.L₃ < L.N :=
  L.ok.order true 2
theorem Nδ : L.N < L.δ :=
  L.ok.bands true true false true 2 3 (by decide)
theorem δy : L.δ < L.y :=
  L.y₀.after false true 3 (by decide) (by decide)
theorem yl : L.y < L.l :=
  L.y₀.right 7 (by decide) (by decide)
theorem lm : L.l < L.m :=
  L.m₀.left 7 (by decide) (by decide)
theorem mn : L.m < L.n :=
  L.m₀.before false false 3 (by decide) (by decide)
theorem nW₄ : L.n < L.W₄ :=
  L.ok.bands false false true true 3 3 (by decide)
theorem W₄q : L.W₄ < L.q :=
  L.q₀.after true true 3 (by decide) (by decide)
theorem qz : L.q < L.z :=
  L.q₀.right 8 (by decide) (by decide)
theorem αρ : L.α < L.ρ :=
  L.ok.order false 0
theorem W₄o : L.W₄ < L.o :=
  L.ok.order true 3
theorem ξs : L.ξ < L.s :=
  L.ok.after true true 0 3 (by decide) (by decide) (by decide) (by decide)
theorem sA : L.s < L.A :=
  L.ok.before true true 1 3 (by decide) (by decide) (by decide) (by decide)
theorem γj : L.γ < L.j :=
  L.ok.after false true 2 6 (by decide) (by decide) (by decide) (by decide)
theorem jδ : L.j < L.δ :=
  L.ok.before false true 3 6 (by decide) (by decide) (by decide) (by decide)

end Row
end
end SPR.N9.Residues
