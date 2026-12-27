import SPR.N8.Twin.Physical

/-!
# The six oriented rows 112255

The four external rows use a common corner. The middle two use the
opposite odd side and exactly the same even side.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open View

def Pattern (k : PhaseChart) (p q : ℕ) (o : Bool) (a b u v w y : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < w ∧ w < y ∧
  cell k p q o a = 1 ∧ cell k p q o b = 1 ∧ cell k p q o u = 2 ∧
  cell k p q o v = 2 ∧ cell k p q o w = 5 ∧ cell k p q o y = 5 ∧
  source k p q o a = 0 ∧ source k p q o b = 2 ∧ source k p q o u = 1 ∧
  source k p q o v = 3 ∧ source k p q o w = 4 ∧ source k p q o y = 6

instance (k : PhaseChart) (p q : ℕ) (o : Bool) (a b u v w y : Fin k.rows) :
    Decidable (Pattern k p q o a b u v w y) := by unfold Pattern; infer_instance

/-- Weak and true root positions, in one common physical coordinate. -/
structure Layout where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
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
  sd : s < d
  dh : d < h
  hw : h < w
  wg : w < g
  gy : g < y
  yj : y < j
  jl : j < l
  vk : v < k
  kw : k < w
  gn : g < n
  nδ : n < δ
  jδ : j ≤ δ
  dg : d ≤ g
  nl : n ≤ l

namespace Layout

variable (A : Layout)

theorem ap : 0 < A.a := A.rp.trans A.ra
theorem ab : A.a < A.b := A.aα.trans A.αb
theorem bp : 0 < A.b := A.ap.trans A.ab
theorem ac : A.a < A.c := A.ab.trans A.bc
theorem cp : 0 < A.c := A.bp.trans A.bc
theorem bu : A.b < A.u := A.bc.trans A.cu
theorem uv : A.u < A.v := A.ui.trans (A.iβ.trans A.βv)
theorem up : 0 < A.u := A.bp.trans A.bu
theorem vp : 0 < A.v := A.up.trans A.uv
theorem vd : A.v < A.d := A.vs.trans A.sd
theorem dw : A.d < A.w := A.dh.trans A.hw
theorem vw : A.v < A.w := A.vd.trans A.dw
theorem uw : A.u < A.w := A.uv.trans A.vw
theorem bw : A.b < A.w := A.bu.trans A.uw
theorem wp : 0 < A.w := A.vp.trans A.vw
theorem wy : A.w < A.y := A.wg.trans A.gy
theorem wδ : A.w < A.δ := A.wg.trans (A.gn.trans A.nδ)
theorem yδ : A.y < A.δ := A.yj.trans_le A.jδ
theorem cv : A.c < A.v := A.cu.trans A.uv
theorem cd : A.c < A.d := A.cv.trans A.vd
theorem cw : A.c < A.w := A.cd.trans A.dw
theorem cy : A.c < A.y := A.cw.trans A.wy
theorem αc : A.α < A.c := A.αb.trans A.bc
theorem cβ : A.c < A.β := A.cu.trans (A.ui.trans A.iβ)
theorem ud : A.u < A.d := A.uv.trans A.vd
theorem βd : A.β < A.d := A.βv.trans A.vd
theorem dy : A.d < A.y := A.dw.trans A.wy
theorem dg' : A.d < A.g := A.dw.trans A.wg

end Layout

end
end SPR.N8.Horizontal
