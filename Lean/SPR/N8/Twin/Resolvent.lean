import Mathlib.Tactic

/-!
# An elementary real resolvent for quartic residuals

The sign change at zero selects a positive square unless the depressed
quartic is even. For an even quartic one can write the two real factors
explicitly, choosing the formula by the discriminant.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

/-- The monic quadratic with centre m and intercept p. -/
def quad (m p t : ℝ) := t^2-2*m*t+p

private theorem root {p q r : ℝ} (hq : q ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ z * ((p + z) ^ 2 - 4 * r) = q ^ 2 := by
  let f (z : ℝ) := z*((p+z)^2-4*r)
  let u := 1+|p|+4*|r|+q^2
  have hu : 1 ≤ u := by unfold u; linarith [abs_nonneg p,abs_nonneg r,sq_nonneg q]
  have hv : 1 ≤ p+u := by unfold u; linarith [neg_le_abs p,abs_nonneg r,sq_nonneg q]
  have hw : 1 ≤ (p+u)^2-4*r := by
    have ht : 1+4*r ≤ p+u := by unfold u; linarith [neg_le_abs p,le_abs_self r,sq_nonneg q]
    linarith only [ht,mul_nonneg (sub_nonneg.mpr hv) (zero_le_one.trans hv)]
  have hh : q^2 ≤ f u := by
    refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hu) hw)
    unfold u
    linarith [abs_nonneg p,abs_nonneg r]
  have h₀ : f 0 < q^2 := by simpa [f] using sq_pos_of_ne_zero hq
  obtain ⟨z,⟨hz,_⟩,he⟩ := intermediate_value_Icc (zero_le_one.trans hu)
    (show ContinuousOn f _ by unfold f; fun_prop) (show q^2 ∈ Set.Icc (f 0) (f u) from ⟨h₀.le,hh⟩)
  exact ⟨z,hz.lt_of_ne (by intro h; rw [← h] at he; exact h₀.ne he),he⟩

private theorem split_even (p r : ℝ) :
    ∃ a b c : ℝ, b + c - a ^ 2 = p ∧ a * (c - b) = 0 ∧ b * c = r := by
  rcases le_total (4*r) (p^2) with h|h
  · let s := Real.sqrt (p^2-4*r)
    have hs : s^2 = p^2-4*r := Real.sq_sqrt (sub_nonneg.mpr h)
    refine ⟨0,(p+s)/2,(p-s)/2,by ring,by ring,?_⟩
    linarith only [hs]
  · have hr : 0 ≤ r := by linarith only [h,sq_nonneg p]
    have hs := Real.sq_sqrt hr
    have ht : 0 ≤ 2*Real.sqrt r-p := by
      nlinarith [Real.sqrt_nonneg r]
    exact ⟨Real.sqrt (2*Real.sqrt r-p),Real.sqrt r,Real.sqrt r,
      by rw [Real.sq_sqrt ht]; ring,by ring,by rw [← sq,hs]⟩

private theorem depressed (p q r : ℝ) :
    ∃ a b c : ℝ, b + c - a ^ 2 = p ∧ a * (c - b) = q ∧ b * c = r := by
  by_cases hq : q = 0
  · rw [hq]
    exact split_even p r
  obtain ⟨z,hz,he⟩ := root (p := p) (r := r) hq
  let a := Real.sqrt z
  have ha : 0 < a := Real.sqrt_pos.mpr hz
  have hs : a^2 = z := Real.sq_sqrt hz.le
  refine ⟨a,(p+z-q/a)/2,(p+z+q/a)/2,?_,?_,?_⟩
  · rw [hs]; ring
  · field_simp; ring
  · field_simp
    rw [← hs] at he
    rw [← hs]
    linarith only [he]

/-- Factorization over the reals, with no uniqueness or simplicity condition. -/
theorem factor_raw (h i j k : ℝ) : ∃ m p n q : ℝ, ∀ t : ℝ,
    t ^ 4 + h * t ^ 3 + i * t ^ 2 + j * t + k = quad m p t * quad n q t := by
  let d := h/4
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := depressed (i-6*d^2) (j-2*d*i+8*d^3)
    (k-d*j+d^2*i-3*d^4)
  refine ⟨-d-a/2,d^2+a*d+b,-d+a/2,d^2-a*d+c,fun t => ?_⟩
  have hh : h = 4*d := by unfold d; ring
  rw [hh]
  unfold quad
  linear_combination -(t+d)^2*h₁ - (t+d)*h₂ - h₃

end
end SPR.N8.Twin
