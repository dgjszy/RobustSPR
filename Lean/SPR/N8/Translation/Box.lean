import SPR.N8.Translation.Interlacing
import SPR.N8.EndRead
import Mathlib.Algebra.Polynomial.Taylor

/-!
# An ordinary translated octic box

Translate the squared-frequency coordinate by c. Keep both odd ends and
the lower even end fixed after that translation, and retain the fraction
r of the translated even width. The Taylor coefficients of both widths
remain nonnegative. Reversing the alternating signs returns independent
ordinary coefficient intervals.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

theorem evenEnd_gap (K : Box 8) : evenEnd K true - evenEnd K false = evenWidth K := by
  apply Polynomial.funext
  intro x
  rw [eval_sub, eval_evenEnd_sub_evenEnd]

theorem oddEnd_gap (K : Box 8) : oddEnd K true - oddEnd K false = oddWidth K := by
  apply Polynomial.funext
  intro x
  rw [eval_sub, eval_oddEnd_sub_oddEnd]

/-- Right translation preserves coefficientwise nonnegativity. -/
theorem taylor_nonneg {c : ℝ} (hc : 0 ≤ c) {p : ℝ[X]} (h : ∀ i, 0 ≤ p.coeff i) (j : ℕ) :
    0 ≤ (taylor c p).coeff j := by
  rw [taylor_coeff, eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  rw [hasseDeriv_coeff]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h _)) (pow_nonneg hc _)

namespace Shift

variable (K : Box 8) (c r : ℝ)

/-- Translated even ends at a given retained width. -/
def even (u : Bool) : ℝ[X] :=
  taylor c (evenEnd K false) + if u then C r * taylor c (evenWidth K) else 0

/-- Both odd ends are translated without further change. -/
def odd (u : Bool) : ℝ[X] := taylor c (oddEnd K u)

@[simp] theorem even_lower : even K c r false = taylor c (evenEnd K false) := by
  simp [even]

theorem even_upper : even K c r true =
    taylor c (evenEnd K false) + C r * taylor c (evenWidth K) := by simp [even]

theorem even_one (u : Bool) : even K c 1 u = taylor c (evenEnd K u) := by
  cases u
  · exact even_lower K c 1
  · rw [even_upper, ← evenEnd_gap, map_sub, C_1, one_mul]
    ring

theorem even_degree (u : Bool) : (even K c r u).natDegree ≤ 4 := by
  have he : (taylor c (evenEnd K false)).natDegree ≤ 4 := by
    rw [natDegree_taylor]
    exact (end_degree K false).1
  cases u
  · rwa [even_lower]
  · rw [even_upper]
    apply natDegree_add_le_of_degree_le he
    exact (natDegree_C_mul_le ..).trans
      ((natDegree_taylor _ _).trans_le ((evenWidth_degree K).trans (by decide)))

theorem odd_degree (u : Bool) : (odd K c u).natDegree ≤ 3 := by
  rw [odd, natDegree_taylor]
  exact (end_degree K u).2

theorem even_top (u : Bool) : (even K c r u).coeff 4 = 1 := by
  have ht := evenEnd_top K false
  have hd := (end_degree K false).1.antisymm
    (le_natDegree_of_ne_zero (show (evenEnd K false).coeff 4 ≠ 0 by rw [ht]; norm_num))
  have hh := coeff_taylor_natDegree c (evenEnd K false)
  rw [leadingCoeff, hd, ht] at hh
  cases u
  · rwa [even_lower]
  · rw [even_upper, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (show (taylor c (evenWidth K)).natDegree < 4 by
        rw [natDegree_taylor]; exact (evenWidth_degree K).trans_lt (by decide)), hh]
    ring

theorem odd_top (hs : K.Stable) (u : Bool) :
    (odd K c u).coeff 3 = (oddEnd K u).coeff 3 := by
  have hd := (end_degree K u).2.antisymm (le_natDegree_of_ne_zero (oddEnd_top hs u).ne)
  have hh := coeff_taylor_natDegree c (oddEnd K u)
  rw [leadingCoeff, hd] at hh
  exact hh

/-- The signed coordinate indexed by the ordinary coefficient number. -/
def axisCoeff (j : Fin 8) (u : Bool) : ℝ :=
  if j.val % 2 = 0 then (even K c r u).coeff (j.val / 2) else (odd K c u).coeff (j.val / 2)

/-- An ordinary lower or upper endpoint, with signs reversed at alternating indices. -/
def endpoint (u : Bool) (j : Fin 8) : ℝ :=
  if j.val / 2 % 2 = 0 then axisCoeff K c r j u else -axisCoeff K c r j (!u)

theorem endpoint_ordered (hc : 0 ≤ c) (hr : 0 ≤ r) (j : Fin 8) :
    endpoint K c r false j ≤ endpoint K c r true j := by
  have h : axisCoeff K c r j false ≤ axisCoeff K c r j true := by
    unfold axisCoeff
    split
    · rw [even_lower, even_upper, coeff_add, coeff_C_mul]
      exact le_add_of_nonneg_right (mul_nonneg hr
        (taylor_nonneg hc (fun i ↦ (width_coeff_nonneg K i).1) _))
    · apply sub_nonneg.mp
      rw [odd, odd, ← coeff_sub, ← map_sub, oddEnd_gap]
      exact taylor_nonneg hc (fun i ↦ (width_coeff_nonneg K i).2) _
  unfold endpoint
  split
  · exact h
  · exact neg_le_neg h

/-- The independent box, with a fixed monic eighth coefficient. -/
def box (hc : 0 ≤ c) (hr : 0 ≤ r) : Box 8 where
  lower := endpoint K c r false
  upper := endpoint K c r true
  ordered := endpoint_ordered K c r hc hr

variable (hc : 0 ≤ c) (hr : 0 ≤ r)

private theorem coeff_corner (e o : Bool) (j : Fin 8) :
    (parityCorner (box K c r hc hr) e o).coeff j =
      (-1)^(j.val / 2) * axisCoeff K c r j (if j.val % 2 = 0 then e else o) := by
  rw [parityCorner_coeff, neg_one_pow_eq_pow_mod_two]
  have h : j.val / 2 % 2 = 0 ∨ j.val / 2 % 2 = 1 := by omega
  generalize (if j.val % 2 = 0 then e else o) = u
  rcases h with h | h <;> cases u <;> simp [box, endpoint, h]

/-- The ordinary vertex convention reproduces the requested even endpoint exactly. -/
theorem evenEnd_box (u : Bool) : evenEnd (box K c r hc hr) u = even K c r u := by
  ext i
  rcases lt_trichotomy i 4 with hi | rfl | hi
  · let j : Fin 8 := ⟨2*i, by omega⟩
    rw [evenEnd, coeff_evenAxis]
    change (-1)^i * (parityCorner (box K c r hc hr) u false).coeff j = _
    rw [coeff_corner]
    simp only [axisCoeff, j, Nat.mul_mod_right, if_true,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  · rw [evenEnd_top, even_top]
  · rw [coeff_eq_zero_of_natDegree_lt ((end_degree _ u).1.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((even_degree K c r u).trans_lt hi)]

/-- The two actual odd endpoints are independent of the even shrink parameter. -/
theorem oddEnd_box (u : Bool) : oddEnd (box K c r hc hr) u = odd K c u := by
  ext i
  by_cases hi : i < 4
  · let j : Fin 8 := ⟨2*i+1, by omega⟩
    rw [oddEnd, coeff_oddAxis]
    change (-1)^i * (parityCorner (box K c r hc hr) false u).coeff j = _
    rw [coeff_corner]
    have hj : j.val % 2 ≠ 0 := by dsimp [j]; omega
    have hd : j.val / 2 = i := by dsimp [j]; omega
    simp only [axisCoeff, if_neg hj, hd]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  · have hh : 3 < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((end_degree _ u).2.trans_lt hh),
      coeff_eq_zero_of_natDegree_lt ((odd_degree K c u).trans_lt hh)]

end Shift
end
end SPR.N8
