import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import SPR.N8.Corridor566.Order

/-!
# Normalized spectra and the retained equalities
-/

namespace SPR.N8.Corridor566

noncomputable section

/-- Nonnegative coefficients of the actual translated width. -/
structure Cubic (f : ℝ → ℝ) : Prop where
  repr : ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    ∀ t, f t = a + b*t + c*t^2 + d*t^3

/-- All four spectra are read at a common scale. -/
structure Scene extends Order where
  g : ℝ
  G : ℝ
  L : ℝ → ℝ
  gp : 0 < g
  Gp : 0 < G

namespace Scene

variable (D : Scene)

def X (t : ℝ) := (D.r-t)*(D.s-t)*(D.h-t)*(D.l-t)
def T (t : ℝ) := (D.τ+t)*((D.c-t)*(D.d-t)*(D.j-t))
def F (t : ℝ) := (D.ρ-t)*(D.π-t)*(D.γ-t)*(D.δ-t)
def f (t : ℝ) := (-(D.α+t))*(D.i-t)*(D.Y-t)*(D.O-t)
def H (t : ℝ) := D.G*((D.ξ-t)*(D.A-t)*(D.B-t))
def h₀ (t : ℝ) := D.g*((D.η-t)*(D.k-t)*(D.n-t))
def E (t : ℝ) := D.F t - D.f t
def gap (t : ℝ) := D.H t - D.h₀ t
def P (t : ℝ) := ((t-D.a)*(t-D.b)*(t-D.m))^2 * D.L t
def S (t : ℝ) := D.X t * D.f t + D.T t * D.h₀ t
def K (t : ℝ) := D.P t + D.T t * D.gap t
def Q (t : ℝ) := D.X t * D.f t + D.T t * D.H t

/-- Only the readings and comparisons used in the projected inequalities.
All zero and sign conditions refer to this one scene. -/
structure Valid : Prop where
  even : Cubic D.E
  odd : Cubic D.gap
  identity : ∀ t, D.P t = D.X t * D.F t + D.T t * D.h₀ t
  start : D.S 0 = 0
  switch : D.K 1 = 0
  other : D.Q D.v = 0
  middle : D.S D.x = 0
  lower : ∀ t, 0 ≤ t → 0 ≤ D.S t
  top : ∀ t, 0 ≤ t → 0 ≤ D.K t
  left : ∀ t, 0 ≤ t → 0 ≤ D.Q t
  radius : ∀ t, 0 ≤ t → t < D.p → 0 < D.L t
  growth : ∀ t y, 0 ≤ t → t < y → y < D.p →
    D.L t * (D.p-y)^2 < D.L y * (D.p-t)^2
  smooth : ∀ t, 0 < t → t < D.p →
    ∃ e, HasDerivAt D.L e t ∧ (D.p-t)*e + 2*D.L t > 0 ∧ (D.τ+t)*e < 2*D.L t

end Scene

end
end SPR.N8.Corridor566
