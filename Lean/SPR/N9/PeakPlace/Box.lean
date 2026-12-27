import SPR.N8.Twin.Factor
import SPR.N8.TailPeak.Maximum
import SPR.N9.PeakJet.Main

/-!
# The unscaled physical 04466 argument with both ninth-order factors
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

/-- Normalize the lower spectrum by its own positive leading coefficient. -/
structure Box where
  τ : ℝ
  x : ℝ
  y : ℝ
  r : ℝ
  c : ℝ
  s : ℝ
  d : ℝ
  h : ℝ
  j : ℝ
  l : ℝ
  z : ℝ
  Λ : ℝ
  τp : 0 < τ
  τr : τ < r
  rc : r < c
  cs : c < s
  sd : s < d
  dx : d < x
  xy : x < y
  yh : y < h
  hj : h < j
  jl : j < l
  lz : l < z
  Λp : 0 < Λ
  L : SPR.N8.Twin.Pair
  E : Fin 5 → ℝ
  D : Fin 4 → ℝ
  ep : ∀ i, 0 ≤ E i
  dp : ∀ i, 0 ≤ D i

namespace Box
variable (B : Box)
def S (t : ℝ) := ((t-B.x)*(t-B.y))^2*((t-B.τ)^2*B.L.val t)*(t+B.Λ)
def W (t : ℝ) := t^4*(t-B.c)*(t-B.d)
def X (t : ℝ) := (t-B.r)*(t-B.s)*(t-B.h)*(B.l-t)
def T (t : ℝ) := t*(t-B.c)*(t-B.d)*(t-B.j)*(B.z-t)
def even (i : Fin 5) (t : ℝ) := B.E i*(B.X t*t^i.val)
def odd (i : Fin 4) (t : ℝ) := B.D i*(B.T t*t^i.val)
def K (t : ℝ) := B.S t-(∑ i, B.even i t)-∑ i, B.odd i t

/-- All three spectra use the original masses. The two contacts are distinct. -/
structure Sheets : Prop where
  even : ∀ t, 0 < t → ∑ i, B.even i t ≤ B.S t
  odd : ∀ t, 0 < t → ∑ i, B.odd i t ≤ B.S t
  both : ∀ t, 0 < t → 0 ≤ B.K t
  poly : ∃ p : Polynomial ℝ, p ≠ 0 ∧ ∀ t, B.K t = p.eval t
  zeros : ∃ u v : ℝ, B.j < u ∧ u < v ∧ v < B.l ∧ B.K u = 0 ∧ B.K v = 0

/-- Only the two readings at η,j are needed from the lower even polynomial.
X denotes minus the monic weak even factor. -/
structure Roots where
  α : ℝ
  η : ℝ
  i : ℝ
  k : ℝ
  n : ℝ
  f : ℝ
  fp : 0 < f
  αp : 0 < α
  αη : α < η
  ηi : η < i
  ix : i < B.x
  xk : B.x < k
  ky : k < B.y
  ln : B.l < n
  eval : B.S B.j = B.X B.j * (f*((B.j-α)*(B.j-i)*(B.j-k)*(n-B.j)))
  fee : B.E 0 ≤ f*((η-α)*(i-η)*(k-η)*(n-η))

theorem cp : 0 < B.c := B.τp.trans (B.τr.trans B.rc)
theorem cd : B.c < B.d := B.cs.trans B.sd
theorem xh : B.x < B.h := B.xy.trans B.yh
theorem dj : B.d < B.j := B.dx.trans (B.xh.trans B.hj)
theorem jp : 0 < B.j := B.cp.trans (B.cd.trans B.dj)
theorem hp : 0 < B.h := B.cp.trans (B.cd.trans (B.dx.trans B.xh))

end Box
end
end SPR.N9.PeakPlace
