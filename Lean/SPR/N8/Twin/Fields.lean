import SPR.N8.Twin.First
import SPR.N8.Middle.Exclusion

/-!
# The fields supplied by the two actual widths

Q denotes the neighbouring lower-even corner. Its positive scale is kept
separate from the upper corner, including for reversed readings.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Middle

def even (L : Layout) (t : ℝ) := (L.r-t)*(L.s-t)*(L.h-t)*(L.l-t)
def upper (L : Layout) (t : ℝ) := (L.α-t)*(L.β-t)*(L.g-t)*(L.δ-t)
def odd (L : Layout) (t : ℝ) := (L.i-t)*(L.k-t)*(L.n-t)
def third (L : Layout) (t : ℝ) := (L.c-t)*(L.d-t)*(L.j-t)

/-- The same pair of widths supplies both the tangent equations and the
comparison at the second true upper odd root. Both widths may have degree
four. Positivity of the neighbouring leading coefficient is derived later. -/
structure Data (S Q : ℝ[X]) extends Initial S where
  E : ℝ[X]
  D : ℝ[X]
  p : ℝ
  f : ℝ
  m : ℝ
  pp : 0 < p
  fp : 0 < f
  top_eq : S.coeff 8 = p*f
  qd : Q.natDegree ≤ 8
  ray : Early.Ray Q
  gap : ∀ t, Q.eval t + p*even toLayout t*E.eval t = S.eval t
  xe : Q.eval x = 0
  ye : Q.eval y = 0
  ue : S.eval u = 0
  ve : S.eval v = 0
  nonneg : ∀ t, 0 < t → 0 ≤ S.eval t
  ecost : E.eval k < f*upper toLayout k
  ew : Width E
  dw : Width D
  value_c : S.eval c = S.coeff 8*even toLayout c*upper toLayout c
  tangent : S.eval b = b*(m*third toLayout b)*D.eval b
  other : ∀ t, 0 < t → 0 ≤ S.eval t-t*(m*third toLayout t)*D.eval t
  oz : odd toLayout b < odd toLayout z

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

theorem dh' : P.d < P.l := P.dh.trans (P.hj.trans P.jl)

theorem ru : P.r < P.u := P.rc.trans P.cu
theorem rv : P.r < P.v := P.ru.trans P.uv
theorem us : P.u < P.s := P.uv.trans P.vs
theorem sh : P.s < P.h := P.sx.trans (P.xy.trans P.yh)
theorem hl : P.h < P.l := P.hj.trans P.jl
theorem bd : P.b < P.d := P.bx.trans (P.xy.trans P.yd)
theorem bj : P.b < P.j := P.bx.trans (P.xy.trans P.yj)
theorem cn : P.c < P.n := P.cg.trans P.gn
theorem cd : P.c < P.d := P.cx.trans (P.xy.trans P.yd)
theorem bz : P.b < P.z := P.bc.trans (P.ck.trans P.kz)
theorem zn : P.z < P.n := P.zg.trans P.gn

end Data

end
end SPR.N8.Twin
