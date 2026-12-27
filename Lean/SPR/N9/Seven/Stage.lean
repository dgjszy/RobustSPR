import SPR.N8.Scale44.Transport

/-!
# The seven readings needed for the lower nonic square
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112
/-- The first five positions use the same layout as the octic.
The last contact p lies beyond the fourth weak odd root. -/
structure Stage extends Distances where
  z : ℝ
  p : ℝ
  o : ℝ
  Λ : ℝ
  lz : P.l < z
  nz : P.n < z
  zp : z < p
  po : p < o
  Λp : 0 < Λ

namespace Stage

variable (B : Stage)

def S (t : ℝ) :=
  ((t - B.P.x) * (t - B.P.z)) ^ 2 * ((t - B.P.τ) ^ 2 * ((B.p - t) ^ 2 * (B.P.g * (t + B.Λ))))
def X (t : ℝ) := (B.P.r - t) * (B.P.s - t) * (B.P.h - t) * (B.P.l - t)
def F (t : ℝ) := (t - B.P.ρ) * (t - B.P.f) * (B.P.γ - t) * (B.P.δ - t)
def T (t : ℝ) := B.P.T t * (B.z - t)
def H (t : ℝ) := B.P.H t * (B.o - t)

/-- All identities are normalized by the leading coefficient of the upper even product. -/
structure Source where
  E : ℝ → ℝ
  D : ℝ → ℝ
  e : ℝ
  diff : HasDerivAt D e B.P.w
  ep : 0 ≤ e
  smooth : Differentiable ℝ E
  monoE : ∀ {x y}, 0 < x → x ≤ y → E x ≤ E y
  monoD : ∀ {x y}, 0 < x → x ≤ y → D x ≤ D y
  eq : ∀ t, B.S t + B.X t * E t = B.P.E t - B.T t * B.H t
  weak : ∀ t, 0 < t → 0 ≤ B.S t - B.T t * D t
  firstEq : B.P.E B.P.a = B.T B.P.a * B.H B.P.a
  secondEq : B.P.E B.P.b = B.T B.P.b * B.H B.P.b
  thirdEq : B.P.E B.P.w = B.T B.P.w * (B.H B.P.w + D B.P.w)
  nonneg : ∀ t, 0 < t → 0 ≤ B.P.E t - B.T t * (B.H t + D t)

theorem wz : B.P.w < B.z := B.P.wl.trans B.lz
theorem wo : B.P.w < B.o := B.wz.trans (B.zp.trans B.po)
theorem dz : B.P.δ < B.z := B.P.dn.trans B.nz
theorem Tw : 0 < B.T B.P.w := mul_pos B.P.Tw (sub_pos.mpr B.wz)

end Stage

end
end SPR.N9.Seven

