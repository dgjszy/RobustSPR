import SPR.N8.Upper566.Frame
import SPR.N8.Upper566.Peel

/-!
# A single normalization of the four physical spectra
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

open Lower44

namespace Frame

variable (F : Frame)

def X := quartic F.r F.s F.h F.l
def T (t : ℝ) := t * cubic F.c F.d F.j t
def lo := quartic F.α F.i F.k F.n
def hi := quartic F.ρ F.f F.γ F.δ
def lowerOdd := cubic F.η F.β F.N
def upperOdd := cubic F.ξ F.A F.B

def P (L : Twin.Pair) (t : ℝ) := ((t - F.a) * (t - F.b) * (t - F.z)) ^ 2 * L.val t

theorem nz : F.N < F.z := (F.zn F.turn).1
theorem hz : F.h < F.z := (F.zn F.turn).2.1
theorem zj : F.z < F.j := (F.zn F.turn).2.2
theorem az : F.a < F.z := F.ab.trans (F.bx.trans F.xz)
theorem zp : 0 < F.z := F.ap.trans F.az
theorem pp : 0 < F.p := F.zp.trans (F.zj.trans F.jp)
theorem pq : F.p < F.q := F.pB.trans (F.Bd.trans F.dq)

end Frame

/-- The odd amplitude has already absorbed the ratio of weak leading coefficients.
Both widths are positive on the open ray and may have missing monomials. -/
structure Reading extends Frame where
  L : Twin.Pair
  g : ℝ
  G : ℝ
  E : ℝ[X]
  D : ℝ[X]
  e : ℝ
  o : ℝ
  gp : 0 < g
  Gp : 0 < G
  ep : 0 < e
  op : 0 < o
  ew : Middle.Width E
  dw : Middle.Width D
  ed : E.natDegree ≤ 3
  dd : D.natDegree ≤ 3

namespace Reading

variable (R : Reading)

def width (t : ℝ) := R.e * R.E.eval t
def gap (t : ℝ) := R.o * R.D.eval t
def S (t : ℝ) := R.P R.L t - R.X t * R.width t
def K (t : ℝ) := R.P R.L t + R.T t * R.gap t
def Q (t : ℝ) := R.S t + R.T t * R.gap t

/-- These equations use actual contacts. Other contacts are unrestricted. -/
structure Valid : Prop where
  even : ∀ t, R.hi t - R.lo t = R.width t
  odd : ∀ t, R.G * R.upperOdd t - R.g * R.lowerOdd t = R.gap t
  upper : ∀ t, R.P R.L t = R.X t * R.hi t + R.T t * (R.g * R.lowerOdd t)
  start : R.S R.τ = 0
  middle : R.S R.x = 0
  other : R.Q R.v = 0
  switch : R.K R.w = 0
  right : R.K R.p = 0
  endPt : R.K R.q = 0
  lower : ∀ t, 0 < t → 0 ≤ R.S t
  left : ∀ t, 0 < t → 0 ≤ R.Q t
  top : ∀ t, 0 < t → 0 ≤ R.K t

end Reading

end
end SPR.N8.Upper566
