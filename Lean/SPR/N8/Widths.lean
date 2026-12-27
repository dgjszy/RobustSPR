import SPR.N8.FixedAxis

/-!
# Both ordinary parity widths in an octic failure

Each width is a cubic or lower. A zero polynomial on either parity would
give a fixed-axis solution. Individual coefficients can still be fixed.
-/

namespace SPR.N8

open Polynomial SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis coeff_evenAxis coeff_oddAxis)

noncomputable section

/-- Width of one ordinary coefficient interval. -/
def width (K : Box 8) (j : Fin 8) : ℝ := K.upper j - K.lower j

theorem width_nonneg (K : Box 8) (j : Fin 8) : 0 ≤ width K j :=
  sub_nonneg.mpr (K.ordered j)

/-- Range of the real part as a polynomial in the squared frequency. -/
def evenWidth (K : Box 8) : ℝ[X] :=
  C (width K 0) + C (width K 2) * X + C (width K 4) * X^2 + C (width K 6) * X^3

/-- Range of the imaginary axis after removing the frequency factor. -/
def oddWidth (K : Box 8) : ℝ[X] :=
  C (width K 1) + C (width K 3) * X + C (width K 5) * X^2 + C (width K 7) * X^3

theorem evenWidth_degree (K : Box 8) : (evenWidth K).natDegree ≤ 3 := by
  unfold evenWidth
  compute_degree

theorem oddWidth_degree (K : Box 8) : (oddWidth K).natDegree ≤ 3 := by
  unfold oddWidth
  compute_degree

/-- Nonnegative ordinary coefficients of both widths. -/
theorem width_coeff_nonneg (K : Box 8) (i : ℕ) :
    0 ≤ (evenWidth K).coeff i ∧ 0 ≤ (oddWidth K).coeff i := by
  simp only [evenWidth, oddWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have h₀ := width_nonneg K 0
  have h₁ := width_nonneg K 1
  have h₂ := width_nonneg K 2
  have h₃ := width_nonneg K 3
  have h₄ := width_nonneg K 4
  have h₅ := width_nonneg K 5
  have h₆ := width_nonneg K 6
  have h₇ := width_nonneg K 7
  constructor <;> split_ifs <;> positivity

private theorem coeff_of_fixed_parity {K : Box 8} {a : ℝ[X]} (ha : K.Contains a)
    {p : ℕ} (h : ∀ j : Fin 8, (j : ℕ) % 2 = p → width K j = 0)
    (k : ℕ) (hk : k % 2 = p) : a.coeff k = (monicPoly K.lower).coeff k := by
  rcases lt_trichotomy k 8 with hlt | rfl | hgt
  · let j : Fin 8 := ⟨k, hlt⟩
    have he : a.coeff j = K.lower j :=
      ((ha.2.2 j).2.trans_eq (sub_eq_zero.mp (h j hk))).antisymm (ha.2.2 j).1
    exact he.trans (coeff_monicPoly K.lower j).symm
  · have hd := monicPoly_degree K.lower
    exact ((congrArg a.coeff ha.2.1.symm).trans ha.1.leadingCoeff).trans
      (((congrArg (monicPoly K.lower).coeff hd.2.symm).trans hd.1.leadingCoeff).symm)
  · rw [coeff_eq_zero_of_natDegree_lt (ha.2.1 ▸ hgt),
      coeff_eq_zero_of_natDegree_lt (show (monicPoly K.lower).natDegree < k by
        rw [(monicPoly_degree K.lower).2]; exact hgt)]

/-- A fixed real or imaginary parity suffices, even for a point box. -/
theorem hasSPR_of_fixed_parity {K : Box 8} (hs : K.Stable)
    (h : (∀ j : Fin 8, (j : ℕ) % 2 = 0 → width K j = 0) ∨
      (∀ j : Fin 8, (j : ℕ) % 2 = 1 → width K j = 0)) : K.HasSPR := by
  apply hasSPR_of_fixed_axis hs
  rcases h with he | ho
  · left
    intro a ha
    ext k
    rw [coeff_evenAxis, coeff_evenAxis, coeff_of_fixed_parity ha he (2*k) (by omega)]
  · right
    intro a ha
    ext k
    rw [coeff_oddAxis, coeff_oddAxis, coeff_of_fixed_parity ha ho (2*k+1) (by omega)]

/-- Failure forces both parity widths to be active at once. -/
theorem active_parity_widths_of_failure {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) :
    (∃ j : Fin 8, (j : ℕ) % 2 = 0 ∧ 0 < width K j) ∧
      ∃ j : Fin 8, (j : ℕ) % 2 = 1 ∧ 0 < width K j := by
  constructor
  · by_contra! h
    exact hf (hasSPR_of_fixed_parity hs
      (.inl (fun j hj ↦ (h j hj).antisymm (width_nonneg K j))))
  · by_contra! h
    exact hf (hasSPR_of_fixed_parity hs
      (.inr (fun j hj ↦ (h j hj).antisymm (width_nonneg K j))))

/-- Each active ordinary width polynomial is strictly positive at every positive point. -/
theorem parity_widths_pos {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR)
    {x : ℝ} (hx : 0 < x) : 0 < (evenWidth K).eval x ∧ 0 < (oddWidth K).eval x := by
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := active_parity_widths_of_failure hs hf
  have h₀ := width_nonneg K 0
  have h₁ := width_nonneg K 1
  have h₂ := width_nonneg K 2
  have h₃ := width_nonneg K 3
  have h₄ := width_nonneg K 4
  have h₅ := width_nonneg K 5
  have h₆ := width_nonneg K 6
  have h₇ := width_nonneg K 7
  simp only [evenWidth, oddWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  constructor
  · fin_cases i <;> norm_num at hi
    · change 0 < width K 0 at hi'
      positivity
    · change 0 < width K 2 at hi'
      positivity
    · change 0 < width K 4 at hi'
      positivity
    · change 0 < width K 6 at hi'
      positivity
  · fin_cases j <;> norm_num at hj
    · change 0 < width K 1 at hj'
      positivity
    · change 0 < width K 3 at hj'
      positivity
    · change 0 < width K 5 at hj'
      positivity
    · change 0 < width K 7 at hj'
      positivity

end

end SPR.N8
