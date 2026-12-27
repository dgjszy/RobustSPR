import SPR.General.Loss.Interlacing
import SPR.General.Pole.Obstruction

/-!
# An explicit monic eleventh-order box with four moving coefficients

Positions 2, 5, 6, 9 vary independently. Reversal symmetry is a property
of the endpoint lists only. The leading coefficient and the constant
coefficient are both fixed at one.
-/

namespace SPR.N11

open Polynomial General General.RadiusBound

noncomputable section

/-- The full lower list, including the leading coefficient. -/
def lo : Fin 12 → ℝ :=
  ![1, 17408000, 304953002, 2743918592000000, 23253350792000000,
    3156817833268229891072, 3156817833268229891072, 23253350792000000,
    2743918592000000, 304953002, 17408000, 1]

/-- The full upper list. -/
def hi : Fin 12 → ℝ :=
  ![1, 17408000, 2238654998, 2743918592000000, 23253350792000000,
    23945047682763770108928, 23945047682763770108928, 23253350792000000,
    2743918592000000, 2238654998, 17408000, 1]

theorem ordered (i : Fin 12) : lo i ≤ hi i := by
  fin_cases i <;> norm_num [lo, hi]

/-- Independent ascending coefficients for the monic polynomial. -/
def box : Box 11 where
  lower i := lo i.castSucc
  upper i := hi i.castSucc
  ordered i := ordered i.castSucc

private theorem support_full (i : Fin 12) :
    lo i < hi i ↔ (i : ℕ) = 2 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 6 ∨ (i : ℕ) = 9 := by
  fin_cases i <;> norm_num [hi, lo]

theorem support (i : Fin 11) :
    box.lower i < box.upper i ↔
      (i : ℕ) = 2 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 6 ∨ (i : ℕ) = 9 := by
  exact support_full i.castSucc

theorem bounds {a : ℝ[X]} (ha : box.Contains a) (i : Fin 12) :
    lo i ≤ a.coeff i ∧ a.coeff i ≤ hi i := by
  induction i using Fin.lastCases with
  | last =>
    have hc : a.coeff 11 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    change 1 ≤ a.coeff 11 ∧ a.coeff 11 ≤ 1
    simp [hc]
  | cast j => exact ha.2.2 j

/-- First twelve coefficients. Only applied to degree at most eleven. -/
def vec (a : ℝ[X]) (i : Fin 12) : ℝ := a.coeff i

/-- Signed even and odd evaluations with the real frequency factor removed. -/
def axis (c : Fin 12 → ℝ) (t : ℝ) (odd : Bool) : ℝ :=
  if odd then c 1 - c 3*t + c 5*t^2 - c 7*t^3 + c 9*t^4 - c 11*t^5
  else c 0 - c 2*t + c 4*t^2 - c 6*t^3 + c 8*t^4 - c 10*t^5

theorem eval_even {a : ℝ[X]} (ha : a.natDegree ≤ 11) (t : ℝ) :
    (evenAxis a).eval t = axis (vec a) t false := by
  have hd : (evenAxis a).natDegree < 6 := Nat.lt_succ_of_le (evenAxis_degree_le ha)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, axis, vec]
  ring

theorem eval_odd {a : ℝ[X]} (ha : a.natDegree ≤ 11) (t : ℝ) :
    (oddAxis a).eval t = axis (vec a) t true := by
  have hd : (oddAxis a).natDegree < 6 := Nat.lt_succ_of_le (oddAxis_degree_le ha)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ, coeff_oddAxis, axis, vec]
  ring

end
end SPR.N11
