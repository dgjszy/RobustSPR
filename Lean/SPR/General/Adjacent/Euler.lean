import SPR.General.Success.Adjacent
import SPR.General.ContactAxes

/-!
# A common weighted derivative for two consecutive moving powers

Writing the two positions as j and j+1, the coefficient multiplier
at the physical power i is floor((i-j)/2). Both moving coefficients
disappear. For an interior pair the new constant is strictly negative
and the leading coefficient strictly positive. The pairing against s*a
is positive on the punctured frequency axis.
-/

namespace SPR.General.Adjacent

open Polynomial RadiusBound WideBoxes Loss

variable {n : ℕ} {K : RawBox n}

noncomputable section

/-- Subtract the indicated multiple of the original parity polynomial. -/
def shift (p : ℝ[X]) (k : ℕ) := euler p - C (k : ℝ) * p

/-- One common polynomial for either parity of the starting index. -/
def pencil (a : ℝ[X]) (j : ℕ) : ℝ[X] :=
  assemble (shift (evenAxis a) ((j + 1) / 2)) (shift (oddAxis a) (j / 2))

theorem coeff_even (a : ℝ[X]) (j i : ℕ) :
    (pencil a j).coeff (2 * i) =
      ((i : ℝ) - ↑((j + 1) / 2 : ℕ)) * a.coeff (2 * i) := by
  rw [pencil, coeff_assemble_even, shift, coeff_sub, coeff_euler, coeff_C_mul,
    coeff_evenAxis]
  have hh : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((i : ℝ) - ↑((j + 1) / 2 : ℕ)) * a.coeff (2 * i) * hh

theorem coeff_odd (a : ℝ[X]) (j i : ℕ) :
    (pencil a j).coeff (2 * i + 1) =
      ((i : ℝ) - ↑(j / 2 : ℕ)) * a.coeff (2 * i + 1) := by
  rw [pencil, coeff_assemble_odd, shift, coeff_sub, coeff_euler, coeff_C_mul,
    coeff_oddAxis]
  have hh : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((i : ℝ) - ↑(j / 2 : ℕ)) * a.coeff (2 * i + 1) * hh

/-- At the two adjacent positions the multipliers are zero. -/
theorem common {a b : ℝ[X]} {j : ℕ}
    (h : ∀ i : ℕ, i ≠ j → i ≠ j + 1 → a.coeff i = b.coeff i) :
    pencil a j = pencil b j := by
  ext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [coeff_even, coeff_even]
    by_cases hk : k = (j + 1) / 2
    · simp [hk]
    · rw [h _ (by omega) (by omega)]
  · rw [coeff_odd, coeff_odd]
    by_cases hk : k = j / 2
    · simp [hk]
    · rw [h _ (by omega) (by omega)]

theorem ends {j : ℕ} (hl : 1 ≤ j) (hu : j + 1 < n)
    {a : ℝ[X]} (ha : K.Contains a) :
    (pencil a j).coeff 0 < 0 ∧ 0 < (pencil a j).coeff n ∧
      (pencil a j).natDegree ≤ n := by
  have he : 0 < a.coeff 0 := K.coeff_pos ha 0
  have ht : 0 < a.coeff n := K.coeff_pos ha (Fin.last _)
  refine ⟨?_, ?_, natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  · rw [show 0 = 2 * (0 : ℕ) from rfl, coeff_even]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast (show 0 < (j+1)/2 by omega))) he
  · rcases Nat.even_or_odd' n with ⟨i, hi | hi⟩
    · rw [hi, coeff_even]
      rw [hi] at ht
      exact mul_pos (sub_pos.mpr (by exact_mod_cast (show (j+1)/2 < i by omega))) ht
    · rw [hi, coeff_odd]
      rw [hi] at ht
      exact mul_pos (sub_pos.mpr (by exact_mod_cast (show j/2 < i by omega))) ht
  · intro i hi
    have hz := coeff_eq_zero_of_natDegree_lt (ha.1.trans_lt hi)
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [coeff_even, hz, mul_zero]
    · rw [coeff_odd, hz, mul_zero]

/-- The two possible Wronskians come from the two parities of j. -/
theorem positive (j : ℕ) (hs : K.Stable) (hn : 2 ≤ n) {a : ℝ[X]} (ha : K.Contains a)
    {w : ℝ} (hw : 0 < w ^ 2) : 0 < Segment.pairing (X * a) (pencil a j) w := by
  obtain ⟨h₀, h₁⟩ := RawBox.wronskians_raw hs hn ha hw
  rw [pairing_axes, evenAxis_X_mul, oddAxis_X_mul, pencil, even_assemble, odd_assemble]
  simp only [shift, eval_sub, eval_mul, eval_neg, eval_C, eval_X, axisWronskianOne,
    axisWronskian, eval_add] at h₀ h₁ ⊢
  rcases (show (j + 1) / 2 = j / 2 ∨ (j + 1) / 2 = j / 2 + 1 by omega) with hj | hj
  · rw [hj]
    linarith only [mul_pos hw h₀]
  · rw [hj, Nat.cast_add, Nat.cast_one]
    linarith only [mul_pos hw h₁]

/-- The activity hypothesis is stated only for the powers in the original box. -/
theorem exists_direction (hs : K.Stable) {j : ℕ} (hl : 1 ≤ j) (hu : j + 1 < n)
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    ∃ D : ℝ[X], D.coeff 0 < 0 ∧ 0 < D.coeff n ∧ D.natDegree ≤ n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < w ^ 2 → 0 < Segment.pairing (X * a) D w := by
  let c := polynomial K.lower
  have hc : K.Contains c := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨h₀, h₁, hd⟩ := ends hl hu hc
  refine ⟨_, h₀, h₁, hd, fun a ha w hw ↦ ?_⟩
  have h : pencil c j = pencil a j := by
    apply common
    intro i hi hi'
    by_cases hlt : i < n + 1
    · let k : Fin (n + 1) := ⟨i, hlt⟩
      have hr := ha.2 k
      rw [← hk k hi hi'] at hr
      exact (polynomial_coeff _ k).trans (le_antisymm hr.1 hr.2)
    · rw [coeff_eq_zero_of_natDegree_lt (hc.1.trans_lt (by omega : n < i)),
        coeff_eq_zero_of_natDegree_lt (ha.1.trans_lt (by omega : n < i))]
  rw [h]
  exact positive j hs (by omega) ha hw

end

end SPR.General.Adjacent
