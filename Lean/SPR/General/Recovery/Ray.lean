import SPR.General.ParityCoprime
import SPR.General.Split.Intervals

/-!
# Recovering a stable polynomial from n phase readings
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n}

/-- The full set of strict tests at one squared frequency t. A numerator
with parity readings u, v supplies x = u and y = t * v. -/
def Accept (K : RawBox n) (t x y : ℝ) : Prop :=
  ∀ a, K.Contains a → 0 < x * (evenAxis a).eval t + y * (oddAxis a).eval t

/-- Both endpoint arrays are multiplied by the same positive number. -/
def Scaled (K J : RawBox n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i, J.lower i = c * K.lower i ∧ J.upper i = c * K.upper i

/-- At degree n the determinant has degree at most n - 1. -/
private theorem determinant (hn : 1 ≤ n) (ha : K.Contains a) (hb : J.Contains b)
    {t : Fin n → ℝ} (ht : Function.Injective t)
    (h : ∀ i, (oddAxis a).eval (t i) * (evenAxis b).eval (t i) =
      (evenAxis a).eval (t i) * (oddAxis b).eval (t i)) :
    oddAxis a * evenAxis b = evenAxis a * oddAxis b := by
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht ?_ ?_
  · intro i
    rw [eval_sub, eval_mul, eval_mul, h i, sub_self]
  rw [Fintype.card_fin]
  apply lt_of_le_of_lt (natDegree_sub_le ..)
  have h₁ := evenAxis_degree_le ha.1.le
  have h₂ := oddAxis_degree_le ha.1.le
  have h₃ := evenAxis_degree_le hb.1.le
  have h₄ := oddAxis_degree_le hb.1.le
  exact max_lt ((natDegree_mul_le ..).trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega))

/-- Only the first polynomial needs to be Hurwitz. -/
theorem ray (hn : 1 ≤ n) (hs : K.Stable) (ha : K.Contains a) (hb : J.Contains b)
    {t : Fin n → ℝ} (ht : Function.Injective t)
    (h : ∀ i, (oddAxis a).eval (t i) * (evenAxis b).eval (t i) =
      (evenAxis a).eval (t i) * (oddAxis b).eval (t i)) :
    ∃ c : ℝ, 0 < c ∧ b = C c * a := by
  have hh := determinant hn ha hb ht h
  have hc := isCoprime_axes_of_hurwitz_factor (b := a) (e := 0) (by decide)
    (by simp) (hs a ha)
  have hp : (evenAxis a).coeff (n / 2) ≠ 0 := by
    rw [coeff_evenAxis]
    exact mul_ne_zero (by positivity) (K.coeff_pos ha ⟨_, by omega⟩).ne'
  have he : evenAxis a ≠ 0 := fun hz ↦ hp (by rw [hz, coeff_zero])
  obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left
    (show evenAxis a ∣ oddAxis a * evenAxis b by rw [hh]; exact dvd_mul_right _ _)
  have hz : q.natDegree = 0 := by
    by_cases hq₀ : q = 0
    · simp [hq₀]
    have hd := (evenAxis_degree_le hb.1.le).trans (le_natDegree_of_ne_zero hp)
    rw [hq, natDegree_mul he hq₀] at hd
    omega
  rw [eq_C_of_natDegree_eq_zero hz] at hq
  have ho : oddAxis b = oddAxis a * C (q.coeff 0) := by
    apply mul_left_cancel₀ he
    rw [← hh, hq]
    ring
  have eq : b = C (q.coeff 0) * a := by
    have hh' := assemble_axes b
    rw [hq, ho] at hh'
    rw [← assemble_axes a, ← hh']
    simp only [assemble, mul_comp, C_comp, map_mul, expand_C]
    ring
  refine ⟨_, ?_, eq⟩
  have hp' := J.coeff_pos hb 0
  rw [eq, coeff_C_mul] at hp'
  exact pos_of_mul_pos_left hp' (K.coeff_pos ha 0).le

end
end SPR.General.Recovery
