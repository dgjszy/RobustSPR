import SPR.General.WideBoxes.Definitions

/-!
# Two linear systems with common separators, frequencies and weights

Powers are ascending. On axis p the polynomial has coefficients at powers
2j+p only. The data for that axis are shared by all tests but the chosen
value in its interval at each frequency may vary from test to test.
-/

namespace SPR.General.Split

open WideBoxes

/-- The internal separators and an atomic measure on squared frequencies. -/
structure Grid (R : Type) (h r : ℕ) where
  d : Fin h → R
  t : Fin r → R
  weight : Fin r → R

/-- Independent intervals in one parity, given by lower ends and half widths. -/
structure Axis (R : Type) (m : ℕ) where
  lo : Fin m → R
  w : Fin m → R

/-- Nonnegative multipliers on the two families of inequalities. -/
structure Dual (R : Type) (h m : ℕ) where
  α : Fin h → R
  β : Fin m → R

variable {R : Type} [Field R] [LinearOrder R]
  {h r m : ℕ} (G : Grid R h r) (p : ℕ) (X : Axis R m)

/-- Positive ordered data. Duplicated test frequencies are permitted. -/
def Grid.Regular : Prop :=
  (∀ a, 0 < G.d a) ∧ StrictMono G.d ∧ (∀ i, 0 < G.t i) ∧ (∀ i, 0 < G.weight i)

/-- The first internal separator lies after the first even root. -/
def sign (p a : ℕ) : R := (-1 : R) ^ ((a + 2 - p) / 2)

/-- Center value on the axis. -/
def Axis.value (u : R) : R := ∑ j, (X.lo j + X.w j) * (-u) ^ j.val

/-- Half width at a nonnegative squared frequency. -/
def Axis.radius (u : R) : R := ∑ j, X.w j * u ^ j.val

/-- Margin of the worst signed value at an internal separator. -/
def gap (a : Fin h) : R :=
  sign p a.val * X.value (G.d a) - X.radius (G.d a)

/-- Weighted test of a single column, in the physical units of that axis. -/
def column (y : Fin r → R) (j : Fin m) : R :=
  ∑ i, G.weight i * G.t i ^ p * (-G.t i) ^ j.val * y i

/-- A value in the full interval at each node, with independent choices across nodes. -/
def InBands (y : Fin r → R) : Prop :=
  ∀ i, |y i - X.value (G.t i)| ≤ X.radius (G.t i)

/-- Weak inequalities at both sets of tests. Positivity of lower ends is retained. -/
def Fits : Prop :=
  (∀ j, 0 < X.lo j) ∧ (∀ j, 0 ≤ X.w j) ∧ (∀ a, 0 ≤ gap G p X a) ∧
    ∃ y, InBands G X y ∧ ∀ j : Fin m, column G p y j ≤ 0

/-- Strict positive separation and strict negative columns. -/
def StrictFits : Prop :=
  (∀ j, 0 < X.lo j) ∧ (∀ j, 0 ≤ X.w j) ∧ (∀ a, 0 < gap G p X a) ∧
    ∃ y, InBands G X y ∧ ∀ j : Fin m, column G p y j < 0

theorem StrictFits.fits (hf : StrictFits G p X) : Fits G p X := by
  obtain ⟨hl, hw, hd, y, hy, hc⟩ := hf
  exact ⟨hl, hw, fun a ↦ (hd a).le, y, hy, fun j ↦ (hc j).le⟩

variable (D : Dual R h m)

/-- The coefficient of the selected value after combining columns. -/
def price (i : Fin r) : R :=
  ∑ j, D.β j * (G.weight i * G.t i ^ p * (-G.t i) ^ j.val)

/-- The coefficient of a lower endpoint after subtracting the weighted margins. -/
def base (j : Fin m) : R :=
  (∑ i, price G p D i * (-G.t i) ^ j.val) -
    ∑ a, D.α a * sign p a.val * (-G.d a) ^ j.val

/-- The least possible coefficient of a half width, including center motion. -/
def extra (j : Fin m) : R :=
  base G p D j + ((∑ a, D.α a * G.d a ^ j.val) -
    ∑ i, |price G p D i| * G.t i ^ j.val)

/-- If all widths outside S vanish, this dual obstructs strict feasibility. -/
def Blocks (S : Set (Fin m)) : Prop :=
  (∀ a, 0 ≤ D.α a) ∧ (∀ j, 0 ≤ D.β j) ∧
  ((∃ a, 0 < D.α a) ∨ (∃ j, 0 < D.β j)) ∧
  (∀ j, 0 ≤ base G p D j) ∧ ∀ j ∈ S, 0 ≤ extra G p D j

/-- A stronger certificate forcing a particular width even with weak margins. -/
def Forces (k : Fin m) : Prop :=
  (∀ a, 0 ≤ D.α a) ∧ (∀ j, 0 ≤ D.β j) ∧
  (∀ j, 0 < base G p D j) ∧ ∀ j, j ≠ k → 0 ≤ extra G p D j

instance (k : Fin m) : Decidable (Forces G p D k) := by unfold Forces; infer_instance

end SPR.General.Split
