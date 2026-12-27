import SPR.General.Split.Blocking

/-!
# Checking both parities of a real independent box

A certificate in rational arithmetic gives a constraint for every real
choice of endpoints. The primal check uses one selected value per parity
and node. The dual check is independent of those selections.
-/

namespace SPR.General.Split

open WideBoxes

variable {h r m : ℕ}

/-- Rational grids are embedded in the reals without rescaling weights. -/
noncomputable def Grid.real (G : Grid ℚ h r) : Grid ℝ h r :=
  ⟨fun a ↦ G.d a, fun i ↦ G.t i, fun i ↦ G.weight i⟩

/-- The exact same multipliers over the reals. -/
noncomputable def Dual.real (D : Dual ℚ h m) : Dual ℝ h m :=
  ⟨fun a ↦ D.α a, fun j ↦ D.β j⟩

theorem Forces.real {G : Grid ℚ h r} {D : Dual ℚ h m} {p : ℕ} {k : Fin m}
    (hf : Forces G p D k) : Forces G.real p D.real k := by
  simp only [Forces, Grid.real, Dual.real, base, extra, sign, price] at hf ⊢
  exact_mod_cast hf

/-- Number of terms of parity p through order n. -/
def length (n p : ℕ) := (n + 2 - p) / 2

/-- Actual power represented by the axis index. -/
def power (n p : ℕ) (j : Fin (length n p)) : Fin (n + 1) :=
  ⟨2 * j.val + p, by have := j.isLt; unfold length at this; omega⟩

variable {n : ℕ}

/-- The lower endpoints and half widths of one parity of a box. -/
def part {R : Type} [Field R] (n p : ℕ) (l u : Fin (n + 1) → R) : Axis R (length n p) :=
  ⟨fun j ↦ l (power n p j), fun j ↦ (u (power n p j) - l (power n p j)) / 2⟩

/-- Both systems use the same grid, without a shared choice of endpoints across nodes. -/
def Both (G : Grid ℝ (n - 2) r) (K : RawBox n) : Prop :=
  Fits G 0 (part n 0 K.lower K.upper) ∧ Fits G 1 (part n 1 K.lower K.upper)

/-- Both separator and column margins are strict on both axes. -/
def StrictBoth (G : Grid ℝ (n - 2) r) (K : RawBox n) : Prop :=
  StrictFits G 0 (part n 0 K.lower K.upper) ∧ StrictFits G 1 (part n 1 K.lower K.upper)

theorem StrictBoth.both {G : Grid ℝ (n - 2) r} {K : RawBox n} (hf : StrictBoth G K) :
    Both G K := ⟨hf.1.fits _ _ _, hf.2.fits _ _ _⟩

variable {G : Grid ℚ (n - 2) r} {K : RawBox n}

/-- A rational dual forces an actual physical coefficient to move, even if
every other endpoint is allowed to vary arbitrarily. -/
theorem Both.moving {p : ℕ} (hf : Both G.real K) (hp : p ≤ 1)
    {D : Dual ℚ (n - 2) (length n p)} {j : Fin (length n p)} (hd : Forces G p D j) :
    K.lower (power n p j) < K.upper (power n p j) := by
  have hx : Fits G.real p (part n p K.lower K.upper) := by
    interval_cases p
    · exact hf.1
    · exact hf.2
  have hw := Forces.positive _ _ _ _ hd.real hx
  simp only [part] at hw
  linarith only [hw]

/-- Select a signed extremal value of the parity interval at each test. -/
def sample (g : Grid ℚ h r) (X : Axis ℚ m) (b : Fin r → Bool) (i : Fin r) : ℚ :=
  X.value (g.t i) + (if b i then 1 else -1) * X.radius (g.t i)

/-- Finite rational verification of strict margins for a specified sample. -/
def Check (g : Grid ℚ h r) (p : ℕ) (X : Axis ℚ m) (b : Fin r → Bool) : Prop :=
  (∀ a, 0 < gap g p X a) ∧ (∀ j : Fin m, column g p (sample g X b) j < 0) ∧
    InBands g X (sample g X b)

instance (g : Grid ℚ h r) (p : ℕ) (X : Axis ℚ m) (b : Fin r → Bool) :
    Decidable (Check g p X b) := by unfold Check InBands; infer_instance

theorem Check.strict {p : ℕ} {b : Fin r → Bool} {l u : Fin (n + 1) → ℚ}
    (hl : ∀ i, K.lower i = (l i : ℝ)) (hu : ∀ i, K.upper i = (u i : ℝ))
    (hc : Check G p (part n p l u) b) :
    StrictFits G.real p (part n p K.lower K.upper) := by
  refine ⟨fun j ↦ K.positive _, fun j ↦ ?_, ?_,
    fun i ↦ (sample G (part n p l u) b i : ℝ), ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr (K.ordered _)) (by norm_num)
  · intro a
    simpa only [gap, Grid.real, sign, Axis.value, Axis.radius, part, hl, hu,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_add, Rat.cast_sub,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero] using
        (Rat.cast_lt (K := ℝ)).mpr (hc.1 a)
  · intro i
    have ht := (Rat.cast_le (K := ℝ)).mpr (hc.2.2 i)
    simp only [Axis.value, Axis.radius, part, Grid.real, hl, hu] at ht ⊢
    push_cast at ht
    exact ht
  · intro j
    have ht := (Rat.cast_lt (K := ℝ)).mpr (hc.2.1 j)
    simp only [column, Grid.real] at ht ⊢
    push_cast at ht
    exact ht

/-- Minimal by inclusion among all boxes with these fixed data.
Attainment has strict margins. Necessity already holds with weak margins. -/
def Least (g : Grid ℝ (n - 2) r) (S : Finset (Fin (n + 1))) : Prop :=
  g.Regular ∧
    (∃ J : RawBox n, StrictBoth g J ∧ ∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
    ∀ J : RawBox n, Both g J → ∀ i ∈ S, J.lower i < J.upper i

theorem Grid.Regular.real {g : Grid ℚ h r} (hg : g.Regular) : g.real.Regular := by
  obtain ⟨hd, hs, ht, hw⟩ := hg
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact Rat.cast_pos.mpr (hd a)
  · exact Rat.cast_lt.mpr (hs hab)
  · exact Rat.cast_pos.mpr (ht i)
  · exact Rat.cast_pos.mpr (hw i)

/-- A finite rational primal check supplies the required real box. -/
theorem attained {l u : Fin (n + 1) → ℚ} {S : Finset (Fin (n + 1))}
    (hs : ∀ i, 0 < l i ∧ l i ≤ u i ∧ (l i < u i ↔ i ∈ S))
    {b c : Fin r → Bool} (he : Check G 0 (part n 0 l u) b)
    (ho : Check G 1 (part n 1 l u) c) :
    ∃ J : RawBox n, StrictBoth G.real J ∧ ∀ i, J.lower i < J.upper i ↔ i ∈ S := by
  let J : RawBox n := ⟨fun i ↦ l i, fun i ↦ u i, fun i ↦ Rat.cast_pos.mpr (hs i).1,
    fun i ↦ Rat.cast_le.mpr (hs i).2.1⟩
  refine ⟨J, ⟨he.strict (fun _ ↦ rfl) (fun _ ↦ rfl),
    ho.strict (fun _ ↦ rfl) (fun _ ↦ rfl)⟩, fun i ↦ ?_⟩
  exact Rat.cast_lt.trans (hs i).2.2

end SPR.General.Split
