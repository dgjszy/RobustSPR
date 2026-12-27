import SPR.N8.Twin.Ratios

/-!
# Actual roots and rows for a block of three initial pairs

All coordinates are measured on the same physical axis. The weak third
odd root may coincide with an unselected upper even root.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open View

def Pattern (k : PhaseChart) (i j : ℕ) (d : Bool) (a b u v x y : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < x ∧ x < y ∧
  cell k i j d a = 1 ∧ cell k i j d b = 1 ∧ cell k i j d u = 2 ∧
  cell k i j d v = 2 ∧ cell k i j d x = 3 ∧ cell k i j d y = 3 ∧
  source k i j d a = 0 ∧ source k i j d b = 2 ∧ source k i j d u = 1 ∧
  source k i j d v = 3 ∧ source k i j d x = 2 ∧ source k i j d y = 4

instance (k : PhaseChart) (i j : ℕ) (d : Bool) (a b u v x y : Fin k.rows) :
    Decidable (Pattern k i j d a b u v x y) := by unfold Pattern; infer_instance

/-- All distances shared by the first three pairs and both completions. -/
structure Layout where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  x : ℝ
  y : ℝ
  r : ℝ
  c : ℝ
  s : ℝ
  d : ℝ
  h : ℝ
  j : ℝ
  l : ℝ
  α : ℝ
  β : ℝ
  g : ℝ
  δ : ℝ
  i : ℝ
  k : ℝ
  n : ℝ
  z : ℝ
  rp : 0 < r
  ra : r < a
  aα : a < α
  αb : α < b
  bc : b < c
  cu : c < u
  ui : u < i
  iβ : i < β
  βv : β < v
  vs : v < s
  sx : s < x
  xk : x < k
  ky : k < y
  yd : y < d
  dh : d < h
  hj : h < j
  jl : j < l
  dg : d < g
  gj : g ≤ j
  jδ : j ≤ δ
  kz : k < z
  zh : z ≤ h
  zg : z < g
  gn : g < n
  nl : n ≤ l
  nδ : n < δ

namespace Layout
variable (L : Layout)

theorem ap : 0 < L.a := L.rp.trans L.ra
theorem ab : L.a < L.b := L.aα.trans L.αb
theorem bp : 0 < L.b := L.ap.trans L.ab
theorem cp : 0 < L.c := L.bp.trans L.bc
theorem bu : L.b < L.u := L.bc.trans L.cu
theorem up : 0 < L.u := L.bp.trans L.bu
theorem uv : L.u < L.v := L.ui.trans (L.iβ.trans L.βv)
theorem vp : 0 < L.v := L.up.trans L.uv
theorem vx : L.v < L.x := L.vs.trans L.sx
theorem xp : 0 < L.x := L.vp.trans L.vx
theorem xy : L.x < L.y := L.xk.trans L.ky
theorem yp : 0 < L.y := L.xp.trans L.xy
theorem bx : L.b < L.x := L.bu.trans (L.uv.trans L.vx)
theorem cx : L.c < L.x := L.cu.trans (L.uv.trans L.vx)
theorem ax : L.a < L.x := L.ab.trans L.bx
theorem yg : L.y < L.g := L.yd.trans L.dg
theorem yj : L.y < L.j := L.yg.trans_le L.gj
theorem yn : L.y < L.n := L.yg.trans L.gn
theorem vk : L.v < L.k := L.vx.trans L.xk
theorem ck : L.c < L.k := L.cx.trans L.xk
theorem cg : L.c < L.g := L.cx.trans (L.xy.trans L.yg)
theorem cj : L.c < L.j := L.cg.trans_le L.gj
theorem ac : L.a < L.c := L.ab.trans L.bc
theorem rc : L.r < L.c := L.ra.trans L.ac
theorem yh : L.y < L.h := L.yd.trans L.dh
theorem gl : L.g < L.l := L.gj.trans_lt L.jl
theorem kg : L.k < L.g := L.kz.trans L.zg
theorem kp : 0 < L.k := L.xp.trans L.xk
theorem kn : L.k < L.n := L.kg.trans L.gn

end Layout

end
end SPR.N8.Twin
