import SPR.N8.Central.Spacing
import SPR.N8.Central.Cap

/-!
# The six positions from cells 22, 33, 44

The oriented root order is shared by both readings. Only inequalities
that follow strictly from the actual rows are required to be strict.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General View

def Pattern (k : PhaseChart) (i j : ℕ) (o : Bool) (a b u v x y : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < x ∧ x < y ∧
  cell k i j o a = 2 ∧ cell k i j o b = 2 ∧ cell k i j o u = 3 ∧
  cell k i j o v = 3 ∧ cell k i j o x = 4 ∧ cell k i j o y = 4 ∧
  source k i j o a = 1 ∧ source k i j o b = 3 ∧ source k i j o u = 2 ∧
  source k i j o v = 4 ∧ source k i j o x = 3 ∧ source k i j o y = 5

instance (k : PhaseChart) (i j : ℕ) (o : Bool) (a b u v x y : Fin k.rows) :
    Decidable (Pattern k i j o a b u v x y) := by unfold Pattern; infer_instance

/-- Actual distances, in order within each of the four lists. -/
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
  i : ℝ
  k : ℝ
  n : ℝ
  ξ : ℝ
  β : ℝ
  N : ℝ
  rp : 0 < r
  αp : 0 < α
  rc : r < c
  αc : α < c
  ca : c < a
  aξ : a < ξ
  ξb : ξ < b
  bs : b < s
  su : s < u
  ui : u < i
  iβ : i < β
  βv : β < v
  vd : v < d
  dx : d < x
  xk : x < k
  ky : k < y
  yh : y < h
  hj : h < j
  jl : j < l
  hN : h < N
  Nl : N ≤ l
  Nn : N < n

namespace Layout

variable (A : Layout)

def e := max A.r A.α
def p := min A.r A.α
theorem ep : 0 < A.e := A.rp.trans_le (le_max_left _ _)
theorem pp : 0 < A.p := lt_min A.rp A.αp
theorem pe : A.p ≤ A.e := (min_le_left _ _).trans (le_max_left _ _)
theorem ec : A.e < A.c := max_lt A.rc A.αc
theorem ea : A.e < A.a := A.ec.trans A.ca
theorem ap : 0 < A.a := A.ep.trans A.ea
theorem ab : A.a < A.b := A.aξ.trans A.ξb
theorem bp : 0 < A.b := A.ap.trans A.ab
theorem sp : 0 < A.s := A.bp.trans A.bs
theorem bu : A.b < A.u := A.bs.trans A.su
theorem up : 0 < A.u := A.bp.trans A.bu
theorem iv : A.i < A.v := A.iβ.trans A.βv
theorem uv : A.u < A.v := A.ui.trans A.iv
theorem ud : A.u < A.d := A.uv.trans A.vd
theorem vx : A.v < A.x := A.vd.trans A.dx
theorem xy : A.x < A.y := A.xk.trans A.ky
theorem yN : A.y < A.N := A.yh.trans A.hN
theorem dN : A.d < A.N := A.dx.trans (A.xy.trans A.yN)
theorem hl : A.h < A.l := A.hj.trans A.jl
theorem ra : A.r < A.a := A.rc.trans A.ca
theorem rs : A.r < A.s := A.ra.trans (A.ab.trans A.bs)
theorem sx : A.s < A.x := A.su.trans (A.uv.trans A.vx)
theorem bx : A.b < A.x := A.bs.trans A.sx
theorem xp : 0 < A.x := A.bp.trans A.bx
theorem yn : A.y < A.n := A.yN.trans A.Nn

end Layout

end
end SPR.N8.Central
