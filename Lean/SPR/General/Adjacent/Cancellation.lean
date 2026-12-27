import SPR.General.Adjacent.Euler
import SPR.General.Witness.Frontier
import SPR.General.Lift.Test

/-!
# Removing extra terms at both ends in a single operation

A polynomial D pairing positively against s*a on the punctured axis,
with negative constant and positive top coefficient, cancels the two
additional coefficients of a weak Laurent numerator independently.
No restriction on the intervening coefficients of the input is needed.
-/

namespace SPR.General.Adjacent

open Polynomial WideBoxes

variable {n : ℕ} {K : RawBox n} {D g : ℝ[X]}

/-- An auxiliary direction, evaluated against the shifted denominator. -/
structure Direction (K : RawBox n) (D : ℝ[X]) : Prop where
  origin : D.coeff 0 < 0
  top : 0 < D.coeff n
  degree : D.natDegree ≤ n
  positive : ∀ a, K.Contains a → ∀ w : ℝ, 0 < w ^ 2 → 0 < Segment.pairing (X * a) D w

/-- The polynomial g stands for g/s with up to one extra power on each side. -/
structure Extended (K : RawBox n) (g : ℝ[X]) : Prop where
  degree : g.natDegree ≤ n + 2
  origin : 0 ≤ g.coeff 0
  top : 0 ≤ g.coeff (n + 2)
  weak : ∀ a, K.Contains a → ∀ w : ℝ, 0 < w ^ 2 → 0 ≤ Segment.pairing (X * a) g w

/-- Continuity fills the missing zero after the polynomial division. -/
private theorem weak_all (hs : K.Stable) {b : ℝ[X]}
    (h : ∀ a, K.Contains a → ∀ w : ℝ, 0 < w ^ 2 → 0 ≤ Segment.pairing a b w) :
    ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w := by
  intro a ha
  apply pairing_nonneg (hs _ ha)
  apply weak_ratio_all_frequencies (hs _ ha)
  intro w hw
  change 0 ≤ (Segment.value b _ / Segment.value a _).re
  rw [Segment.real_ratio]
  exact div_nonneg (h a ha w (sq_pos_of_pos hw)) (Complex.normSq_nonneg _)

private theorem divide_both {p : ℝ[X]} (hd : p.natDegree ≤ n + 2)
    (h₀ : p.coeff 0 = 0) (h₁ : p.coeff (n + 2) = 0) :
    X * p.divX = p ∧ p.divX.natDegree ≤ n := by
  refine ⟨by simpa [h₀] using X_mul_divX_add p, ?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_divX]
  rcases eq_or_lt_of_le (show n + 2 ≤ i + 1 by omega) with he | he
  · rwa [← he]
  · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt he)

private theorem pairing_adjust (a D g : ℝ[X]) (r u w : ℝ) :
    Segment.pairing a (g + C r * D - C u * (X * (X * D))) w =
    Segment.pairing a g w + (r + u * w^2) * Segment.pairing a D w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

/-- A weak extended numerator with a strictly positive extra coefficient
gives a solution of the exact original problem on this very input. -/
theorem Direction.solve (h : Direction K D) (hs : K.Stable) (hg : Extended K g)
    (he : 0 < g.coeff 0 ∨ 0 < g.coeff (n + 2)) : K.Solved := by
  let r := g.coeff 0 / (-D.coeff 0)
  let u := g.coeff (n + 2) / D.coeff n
  have hr : 0 ≤ r := div_nonneg hg.origin (neg_pos.mpr h.origin).le
  have hu : 0 ≤ u := div_nonneg hg.top h.top.le
  have hm (w : ℝ) (hw : 0 < w ^ 2) : 0 < r + u * w^2 := by
    rcases he with he | he
    · exact add_pos_of_pos_of_nonneg (div_pos he (neg_pos.mpr h.origin))
        (mul_nonneg hu hw.le)
    · exact add_pos_of_nonneg_of_pos hr (mul_pos (div_pos he h.top) hw)
  let p := g + C r * D - C u * (X * (X * D))
  have he₀ : p.coeff 0 = 0 := by
    have hh : r * (-D.coeff 0) = g.coeff 0 :=
      div_mul_cancel₀ _ (neg_pos.mpr h.origin).ne'
    simp only [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero]
    linarith
  have he₁ : p.coeff (n + 2) = 0 := by
    rw [show p = g + C r * D - C u * (X * (X * D)) from rfl,
      coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul,
      coeff_X_mul, coeff_X_mul, coeff_eq_zero_of_natDegree_lt
        (h.degree.trans_lt (by omega : n < n + 2)), mul_zero, add_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ h.top.ne').symm
  have hd : p.natDegree ≤ n + 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
    simp only [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (hg.degree.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega : n < j + 1 + 1)),
      coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega : n < j)), mul_zero,
      add_zero, sub_zero]
  obtain ⟨hx, hd'⟩ := divide_both hd he₀ he₁
  have hp (a) (ha : K.Contains a) (w : ℝ) (hw : 0 < w ^ 2) :
      0 < Segment.pairing a p.divX w := by
    have hpos : 0 < Segment.pairing (X * a) p w := by
      rw [show p = g + C r * D - C u * (X * (X * D)) from rfl, pairing_adjust]
      exact add_pos_of_nonneg_of_pos (hg.weak a ha w hw)
        (mul_pos (hm w hw) (h.positive a ha w hw))
    rw [← hx, Pole.pair_shift] at hpos
    exact pos_of_mul_pos_right hpos hw.le
  have hnn := Witness.weak_coefficients hs hd'
    (weak_all hs (fun a ha w hw ↦ (hp a ha w hw).le))
  exact RawBox.solved_of_open_axis hs hd' (hnn _) (hnn _) hp

/-- If the original weak cone is trivial then so is the extended cone
with just two sign conditions, provided the auxiliary direction exists. -/
theorem Direction.excludes (h : Direction K D) (hs : K.Stable) (ht : K.NegativeTests)
    (hg : Extended K g) : g = 0 := by
  by_cases he : 0 < g.coeff 0 ∨ 0 < g.coeff (n + 2)
  · exact (Witness.not_tests hs (h.solve hs hg he) ht).elim
  push Not at he
  obtain ⟨hx, hd⟩ := divide_both hg.degree (he.1.antisymm hg.origin) (he.2.antisymm hg.top)
  have hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a g.divX w := by
    apply weak_all hs
    intro a ha w hw
    have hs' := hg.weak a ha w hw
    rw [← hx, Pole.pair_shift] at hs'
    exact nonneg_of_mul_nonneg_right hs' hw
  by_contra hne
  have hb : g.divX ≠ 0 := fun hz ↦ hne (by simpa [hz] using hx.symm)
  obtain ⟨a, ha, w, hneg⟩ := ht g.divX hb hd
  exact hneg.not_ge (hw a ha w)

end SPR.General.Adjacent
