import SPR.N8.Horizontal.Physical
import SPR.N8.Central.Actual

/-!
# Four vertical contacts and two neighbours in the reversed chart

The same leading coefficients are used for all contact readings. Index 3
is the middle weak odd root and index 4 the following weak even root.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open View

/-- The common upper corner has four contacts in cells 2 and 6. -/
def Pattern (k : PhaseChart) (p q : ℕ) (a b u v w y : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < w ∧ w < y ∧
  cell k p q true a = 2 ∧ cell k p q true b = 2 ∧ cell k p q true u = 3 ∧
  cell k p q true v = 3 ∧ cell k p q true w = 6 ∧ cell k p q true y = 6 ∧
  source k p q true a = 1 ∧ source k p q true b = 3 ∧ source k p q true u = 2 ∧
  source k p q true v = 4 ∧ source k p q true w = 5 ∧ source k p q true y = 7

instance (k : PhaseChart) (p q : ℕ) (a b u v w y : Fin k.rows) :
    Decidable (Pattern k p q a b u v w y) := by unfold Pattern; infer_instance

/-- Four weak even roots r,c,d,j and three weak odd roots i,s,h.
The upper odd roots are α,β,g. The upper even roots are l,m,n,o. -/
structure Layout where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  y : ℝ
  r : ℝ
  c : ℝ
  d : ℝ
  j : ℝ
  i : ℝ
  s : ℝ
  h : ℝ
  α : ℝ
  β : ℝ
  g : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  e : ℝ
  rp : 0 < r
  ri : r < i
  ia : i < a
  aα : a < α
  αm : α < m
  mb : m < b
  bc : b < c
  cu : c < u
  ue : u < e
  eβ : e < β
  βv : β < v
  vs : v < s
  sd : s < d
  dh : d < h
  hw : h < w
  wg : w < g
  go' : g < o
  oy : o < y
  yj : y < j
  li : l ≤ i
  vn : v < n
  nh : n ≤ h

namespace Layout

variable (A : Layout)

theorem ip : 0 < A.i := A.rp.trans A.ri
theorem ap : 0 < A.a := A.ip.trans A.ia
theorem αb : A.α < A.b := A.αm.trans A.mb
theorem ab : A.a < A.b := A.aα.trans A.αb
theorem bp : 0 < A.b := A.ap.trans A.ab
theorem ac : A.a < A.c := A.ab.trans A.bc
theorem cp : 0 < A.c := A.bp.trans A.bc
theorem bu : A.b < A.u := A.bc.trans A.cu
theorem uβ : A.u < A.β := A.ue.trans A.eβ
theorem uv : A.u < A.v := A.uβ.trans A.βv
theorem up : 0 < A.u := A.bp.trans A.bu
theorem vp : 0 < A.v := A.up.trans A.uv
theorem vd : A.v < A.d := A.vs.trans A.sd
theorem dw : A.d < A.w := A.dh.trans A.hw
theorem vw : A.v < A.w := A.vd.trans A.dw
theorem uw : A.u < A.w := A.uv.trans A.vw
theorem bw : A.b < A.w := A.bu.trans A.uw
theorem wp : 0 < A.w := A.vp.trans A.vw
theorem gy : A.g < A.y := A.go'.trans A.oy
theorem wy : A.w < A.y := A.wg.trans A.gy
theorem yp : 0 < A.y := A.wp.trans A.wy
theorem cv : A.c < A.v := A.cu.trans A.uv
theorem cd : A.c < A.d := A.cv.trans A.vd
theorem cw : A.c < A.w := A.cd.trans A.dw
theorem cy : A.c < A.y := A.cw.trans A.wy
theorem αc : A.α < A.c := A.αb.trans A.bc
theorem cβ : A.c < A.β := A.cu.trans A.uβ
theorem ud : A.u < A.d := A.uv.trans A.vd
theorem βd : A.β < A.d := A.βv.trans A.vd
theorem dy : A.d < A.y := A.dw.trans A.wy
theorem dg : A.d < A.g := A.dw.trans A.wg
theorem dj : A.d < A.j := A.dy.trans A.yj
theorem rc : A.r < A.c := A.ri.trans (A.ia.trans A.ac)
theorem dp : 0 < A.d := A.cp.trans A.cd

end Layout

end
end SPR.N8.Vertical
