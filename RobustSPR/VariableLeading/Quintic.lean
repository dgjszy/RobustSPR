import RobustSPR.N6
import SPR.N5.Raw.Exclusion
import SPR.N5.FixedFirst.Reverse
import SPR.N5.Saturation.Ratio

/-!
# Degree five with a variable leader and prescribed fixed positions
-/

namespace SPR.N5.Direct

/-- Quintic boxes with a positive, possibly variable leading coefficient.
The other five intervals may also be degenerate. -/
theorem variableLeading : General.V 5 :=
  Raw.synthesis (N6.Direct.general_of_sextic N6.Direct.robustSPR)

open Polynomial General General.WideBoxes

/-- A fixed constant gives a strict quartic. Restoring only the top
coefficient by any sufficiently small positive value solves the exact problem. -/
theorem fixedConstant {K : RawBox 5} (hs : K.Stable) (hf : K.lower 0 = K.upper 0) :
    ∃ b : ℝ[X], b.natDegree = 4 ∧
      (∀ a, K.Contains a → a.coeff 5 * b.coeff 3 < a.coeff 4 * b.coeff 4 ∧
        ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e * X^5).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^5) w :=
  Proper.bottomFixed hs hf

/-- A fixed leader gives a quintic with a simple zero at zero. A small
uniform constant corrects the zero frequency as well. -/
theorem fixedLeader {K : RawBox 5} (hs : K.Stable) (hf : K.lower 5 = K.upper 5) :
    ∃ b : ℝ[X], b.natDegree = 5 ∧ b.coeff 0 = 0 ∧ 0 < b.coeff 1 ∧
      (∀ a, K.Contains a → a.coeff 0 * b.coeff 2 < a.coeff 1 * b.coeff 1 ∧
        ∀ w : ℝ, w ≠ 0 → 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e) w :=
  Proper.topFixed hs hf

/-- A fixed fourth coefficient also gives a strict quartic, even when both
the leading and the constant intervals are nondegenerate. -/
theorem fixedFourth {K : RawBox 5} (hs : K.Stable) (hf : K.lower 4 = K.upper 4) :
    ∃ b : ℝ[X], b.natDegree = 4 ∧
      (∀ a, K.Contains a → a.coeff 5 * b.coeff 3 < a.coeff 4 * b.coeff 4 ∧
        ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e * X^5).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^5) w :=
  FixedFourth.fourthFixed hs hf

/-- A fixed linear coefficient permits the reversed construction with a
uniform constant correction. -/
theorem fixedLinear {K : RawBox 5} (hs : K.Stable) (hf : K.lower 1 = K.upper 1) :
    ∃ b : ℝ[X], b.natDegree = 5 ∧ b.coeff 0 = 0 ∧ 0 < b.coeff 1 ∧
      (∀ a, K.Contains a → a.coeff 0 * b.coeff 2 < a.coeff 1 * b.coeff 1 ∧
        ∀ w : ℝ, w ≠ 0 → 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e) w :=
  FixedFourth.linearFixed hs hf

/-- Fixing the linear coefficient also permits a strict quartic, followed
by a uniform small positive quintic term. -/
theorem fixedLinearProper {K : RawBox 5} (hs : K.Stable) (hf : K.lower 1 = K.upper 1) :
    ∃ b : ℝ[X], b.natDegree = 4 ∧
      (∀ a, K.Contains a → a.coeff 5 * b.coeff 3 < a.coeff 4 * b.coeff 4 ∧
        ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e * X^5).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^5) w :=
  FixedFirst.strict hs hf

/-- A single strict sextic attains the largest possible leading ratio.
This is an auxiliary degree for use in two-scale synthesis. -/
theorem maximalSextic {K : RawBox 5} (hs : K.Stable) :
    (∃ g : ℝ[X], g.natDegree = 6 ∧ 0 < g.coeff 5 ∧
      g.coeff 6 * K.upper 4 = g.coeff 5 * K.lower 5 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a g w) ∧
    (∀ g : ℝ[X], g.natDegree ≤ 6 →
      (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a g w) →
      g.coeff 6 * K.upper 4 ≤ g.coeff 5 * K.lower 5) :=
  ⟨Saturation.endpoint hs, fun _ ↦ Saturation.maximal⟩

/-- The strict shifted pairing for a quintic box has no further loss
beyond the constraint at frequency zero. -/
theorem interfaceRatio {K : RawBox 5} (hs : K.Stable) {r : ℝ} (hr : 0 ≤ r) :
    (∃ d, Interface.Fits K r d) ↔ r * K.upper 1 < K.lower 0 :=
  Saturation.interval hs (variableLeading K hs) hr

/-- Complete support classification for the lower quintic obstruction.
The negative tests exclude all nonzero real polynomials of degree at most four. -/
theorem quarticSupport (S : Finset (Fin 6)) :
    (∃ K : RawBox 5, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 4 →
        ∃ a, K.Contains a ∧ ∃ w : ℝ, 0 < w ∧ ratioRe a b w < 0) ↔
    0 ∈ S ∧ 1 ∈ S ∧ 4 ∈ S := by
  refine ⟨?_, FixedFirst.realize S⟩
  rintro ⟨K, hs, hm, hn⟩
  have h := FixedFirst.required hs (by
    rintro ⟨b, hd, hb⟩
    obtain ⟨a, ha, w, _, hw⟩ := hn b (by rintro rfl; simp at hd) hd.le
    exact hw.not_ge (hb _ ha w).le)
  exact ⟨(hm 0).mp h.1, (hm 1).mp h.2.1, (hm 4).mp h.2.2⟩

/-- The reversed classification excludes every nonzero quintic or lower
degree polynomial with zero constant. Only nonzero frequencies are needed. -/
theorem zeroSupport (S : Finset (Fin 6)) :
    (∃ K : RawBox 5, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 5 → b.coeff 0 = 0 →
        ∃ a, K.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0) ↔
    1 ∈ S ∧ 4 ∈ S ∧ 5 ∈ S := by
  refine ⟨?_, FixedFirst.realize_high S⟩
  rintro ⟨K, hs, hm, hn⟩
  have h := FixedFirst.required_high hs (by
    rintro ⟨b, hd, h₀, hb⟩
    obtain ⟨a, ha, w, hw, h⟩ := hn b (by rintro rfl; simp at hd) hd.le h₀
    exact h.not_ge (hb _ ha w hw).le)
  exact ⟨(hm 1).mp h.1, (hm 4).mp h.2.1, (hm 5).mp h.2.2⟩

/-- The exact minimum is three for the obstruction to a common quartic.
This auxiliary problem has one less degree than the original problem. -/
theorem quarticMinimum :
    (∀ S : Finset (Fin 6), S.card ≤ 2 → ∀ K : RawBox 5, K.Stable →
      (∀ i, K.lower i < K.upper i → i ∈ S) →
      ∃ b : ℝ[X], b.natDegree = 4 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ∧
    (∃ K : RawBox 5, K.Stable ∧
      (∀ i, K.lower i < K.upper i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6))) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 4 →
        ∃ a, K.Contains a ∧ ∃ w : ℝ, ratioRe a b w < 0) :=
  ⟨fun S hc _ hs hm ↦ Block.two S hc hs hm,
    Block.box, Block.stable, Block.support, Block.excludes⟩

end SPR.N5.Direct
