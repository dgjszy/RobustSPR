import SPR.N8.RemainingLists

/-!
# Five contacts on the true reversed octic chart

The first four contacts are in cells 0,1,1,4. The fifth either stays
in cell 4 or moves to cell 5. Distinguish closed comparisons from strict
ones at unselected endpoints. All contacts belong to one witness.
-/

namespace SPR.N8.Back

open General View

/-- Same lower corner at the last two contacts, or a change to the upper even end. -/
def Pattern (k : PhaseChart) (p q : ℕ) (changeEnd : Bool) (t a b x z : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ t < a ∧ a < b ∧ b < x ∧ x < z ∧
  cell k p q true t = 0 ∧ cell k p q true a = 1 ∧ cell k p q true b = 1 ∧
  cell k p q true x = 4 ∧ cell k p q true z = (if changeEnd then 5 else 4) ∧
  source k p q true t = 1 ∧ source k p q true a = 0 ∧ source k p q true b = 2 ∧
  source k p q true x = 3 ∧ source k p q true z = (if changeEnd then 6 else 5)

instance (k : PhaseChart) (p q : ℕ) (c : Bool) (t a b x z : Fin k.rows) :
    Decidable (Pattern k p q c t a b x z) := by unfold Pattern; infer_instance

/-- Physical root positions for both five-row patterns. -/
structure Layout where
  switched : Bool
  τ : ℝ
  a : ℝ
  b : ℝ
  x : ℝ
  z : ℝ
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
  ρ : ℝ
  f : ℝ
  γ : ℝ
  δ : ℝ
  η : ℝ
  β : ℝ
  N : ℝ
  pos : 0 < α
  first : α < τ
  head : τ < r
  ra : r < a
  ar : a < ρ
  re : ρ < η
  eb : η < b
  bc : b < c
  cs : c < s
  sd : s < d
  cf : c ≤ f
  fi : f < i
  id : i ≤ d
  dx : d < x
  xb : x < β
  bk : β < k
  bh : β ≤ h
  kg : k < γ
  gj : γ ≤ j
  hj : h < j
  jd : j ≤ δ
  dn : δ < n
  gn : γ < N
  nl : N ≤ l
  jl : j < l
  kz : k < z
  zz : switched = false → z < h
  zn : switched = true → N < z ∧ h < z ∧ z < j

namespace Layout

variable (L : Layout)

theorem tp : 0 < L.τ := L.pos.trans L.first
theorem rp : 0 < L.r := L.tp.trans L.head
theorem ap : 0 < L.a := L.rp.trans L.ra
theorem ab : L.a < L.b := L.ar.trans (L.re.trans L.eb)
theorem bp : 0 < L.b := L.ap.trans L.ab
theorem bs : L.b < L.s := L.bc.trans L.cs
theorem bi : L.b < L.i := L.bc.trans_le (L.cf.trans L.fi.le)
theorem ix : L.i < L.x := L.id.trans_lt L.dx
theorem bx : L.b < L.x := L.bi.trans L.ix
theorem xk : L.x < L.k := L.xb.trans L.bk
theorem xh : L.x < L.h := L.xb.trans_le L.bh
theorem xz : L.x < L.z := L.xk.trans L.kz
theorem bf : L.b < L.f := L.bc.trans_le L.cf
theorem bg : L.b < L.γ := L.bx.trans (L.xk.trans L.kg)
theorem xn : L.x < L.n := L.xh.trans (L.hj.trans_le (L.jd.trans L.dn.le))
theorem bn : L.b < L.n := L.bx.trans L.xn
theorem zl : L.z < L.l := by
  cases he : L.switched
  · exact (L.zz he).trans (L.hj.trans L.jl)
  · exact (L.zn he).2.2.trans L.jl

end Layout

end SPR.N8.Back
