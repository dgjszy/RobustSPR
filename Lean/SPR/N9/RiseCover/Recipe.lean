import Mathlib.Tactic

/-!
# Scalar bounds for the rising central range

A box has three coordinates. Lower and upper endpoints are stored
in pairs. The same formulas are used for computation over ℚ and for
the inequalities over ℝ. Evaluation alone does not assert soundness.
-/

namespace SPR.N9.RiseCover

/-- Endpoints for P, the odd displacement, and the reciprocal of I. -/
structure Cell (K : Type) where
  p : K
  P : K
  d : K
  D : K
  u : K
  X : K

namespace Cell

variable {K : Type} [Field K] [LinearOrder K] (b : Cell K)

/-- Intersect with the known orders d < P and X < 1/(1+d). -/
def clip : Cell K :=
  ⟨max b.p b.d, b.P, b.d, min b.D b.P, b.u, min b.X (1 / (1 + b.d))⟩

def Y := 1 - b.P * b.X

def slack := 1 - max 0 (b.p - b.D) * (1 + b.p) / (4 * b.p)

/-- The upper bound on the moving even factor for a given lower bound R. -/
def weight (R : K) :=
  min (1 / b.Y) ((2 - b.p - R + b.Y) ^ 2 / (4 * b.Y))

def root (C : K) := max 0 (b.p * (1 + b.D) / C - b.D)

def improve (C : K) := min 2 (1 - b.p + b.slack * b.weight (b.root C))

/-- Two preliminary improvements. The last step uses their common root bound. -/
def R := b.root (b.improve (b.improve 2))

def C := min 2 (1 - b.p + b.slack * b.weight b.R)

def W := (b.P + b.R) / (b.P + b.R + 2 * b.P * (1 - b.R))

def drop := max 0 (b.P - b.D) * b.W

def E := (b.P - b.drop) / (1 - b.drop)

def V := max 1 ((1 + b.d) * (1 - (b.P - b.d) * b.X) / (b.E * b.C))

def firstCap := if b.u < b.V then (1 - b.u) / (b.V - b.u) else 1

def secondCap :=
  if 0 < b.u * b.d then
    (1 - b.u) * (1 - b.u - b.d * b.u) / (b.u * b.d * (1 - b.P * b.u))
  else 1

def chi := min 1 (min b.firstCap b.secondCap)

def fee := 1 + (1 - b.chi) * b.u * (1 - b.P + 2 * b.d) / 2

def F := (1 - b.X) ^ 2 * (1 + b.p)
def A := b.C - b.F
def B := b.C * (1 - b.P) + b.F * b.d

def strong : Prop := b.E * b.Y * (b.P - b.d) ≤ b.d ^ 2 * (1 + b.P)

instance : Decidable b.strong := by unfold strong; infer_instance

/-- Amount kept from the joint slope. Truncated at one so both replacements
are monotone on the unit square. -/
def slope :=
  min 1 (b.d + b.E / (1 + b.P) * b.Y * (if b.strong then 1 else b.Y))

def constant := b.A + b.C * b.X - b.slope * b.A * b.X

def linear :=
  b.P * (b.A + b.C * b.X) - (b.B + b.C * b.Y) +
    b.slope * (b.B * b.X + b.A * b.Y)

def quadratic := b.P * (b.B + b.C * b.Y) + b.slope * b.B * b.Y

def ceiling := b.constant + max 0 b.linear ^ 2 / (4 * b.quadratic)

/-- A disjunction of algebraic tests. Every alternative requires
a separate implication on a cell that actually contains data. -/
def pass : Bool :=
  decide (b.P ≤ b.p ∨ b.D ≤ b.d ∨ b.X ≤ b.u ∨ 1 ≤ b.p + b.R ∨
    b.E * b.C ≤ b.p * (1 + b.d) ∨ b.A ≤ 0 ∨ b.E * b.ceiling ≤ b.fee)

end Cell
end SPR.N9.RiseCover
