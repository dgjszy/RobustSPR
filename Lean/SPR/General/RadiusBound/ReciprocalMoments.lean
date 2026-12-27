import Mathlib

/-!
# The reciprocal-moment inequality in G148

The two variance inequalities and weighted Cauchy–Schwarz are valid for
a finite distribution supported outside the open unit interval. They
supply the universal nine-quarters bound on the auxiliary pivot cost.
-/
namespace SPR.General.RadiusBound

open scoped BigOperators

private theorem endpoint_bound {a b z : ℝ} (hz₁ : -1 ≤ z) (hz₂ : z ≤ 1)
    (hB : 0 ≤ b+a) (hvariance : (1 + z)*max 1 (a ^ 2) ≤ b+a)
    (hcauchy : (a - 1)^2 ≤ (1 - z)*(b-a)) :
    (1+z)*(b-|a|+max 1 (a^2)) ≤ (9/4 : ℝ)*(b+a) := by
  have habs : -|a| ≤ a := neg_abs_le _
  have hP : 0 ≤ 1+z := by linarith
  by_cases hz : z ≤ 0
  · have h₀ := mul_le_mul_of_nonneg_left (show b-|a| ≤ b+a by linarith) hP
    have h₁ := mul_nonneg (neg_nonneg.mpr hz) hB
    nlinarith only [h₀, h₁, hvariance, hB]
  · have hz' : 0 ≤ z := le_of_not_ge hz
    have h₀ : max 1 (a^2)-|a|-a ≤ (1-z)*(b+a) := by
      have hh : a^2-2*z*a+1 ≤ (1-z)*(b+a) := by nlinarith only [hcauchy]
      rw [sub_sub, sub_le_iff_le_add]
      apply le_trans _ (add_le_add_left hh (|a|+a))
      apply max_le
      · by_cases ha : 0 ≤ a
        · rw [abs_of_nonneg ha]
          nlinarith only [sq_nonneg a, mul_nonneg (sub_nonneg.mpr hz₂) ha]
        · rw [abs_of_neg (lt_of_not_ge ha)]
          nlinarith only [sq_nonneg a, mul_nonpos_of_nonneg_of_nonpos hz' (le_of_not_ge ha)]
      · by_cases ha : 0 ≤ a
        · rw [abs_of_nonneg ha]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hz₂) ha]
        · rw [abs_of_neg (lt_of_not_ge ha)]
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos hz' (le_of_not_ge ha)]
    have h₁ : b-|a|+max 1 (a^2) ≤ (2-z)*(b+a) := by
      nlinarith only [h₀]
    apply (mul_le_mul_of_nonneg_left h₁ hP).trans
    have h₂ : (1+z)*(2-z) ≤ (9/4 : ℝ) := by nlinarith only [sq_nonneg (z-1/2)]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hB
    nlinarith only [h₃]

/-- G148's scalar inequality from its explicit moment assumptions. -/
theorem pivot_moment_bound {a b z q : ℝ} (hz₁ : -1 ≤ z) (hz₂ : z ≤ 1)
    (hb : |a| ≤ b) (hq₁ : 0 ≤ q) (hq₂ : q ≤ 1)
    (hvarPlus : (1 + z)*max 1 (a^2) ≤ b + a) (hvarMinus : (1 - z)*max 1 (a^2) ≤ b-a)
    (hcPlus : (a - 1)^2 ≤ (1 - z)*(b-a)) (hcMinus : (a + 1)^2 ≤ (1 + z)*(b+a)) :
    |q-(1-z)/2| *(b-|a|+max 1 (a^2)) ≤ (9/8 : ℝ)*(b+(2*q-1)*a) := by
  let E := b-|a|+max 1 (a^2)
  have hE : 0 ≤ E := add_nonneg (sub_nonneg.mpr hb) (zero_le_one.trans (le_max_left _ _))
  have hBPlus : 0 ≤ b+a := by linarith only [hb, neg_abs_le a]
  have hBMinus : 0 ≤ b-a := by linarith only [hb, le_abs_self a]
  have hp := endpoint_bound hz₁ hz₂ hBPlus hvarPlus hcPlus
  have hn : (1-z)*E ≤ (9/4 : ℝ)*(b-a) := by
    have h := endpoint_bound (a := -a) (b := b) (z := -z) (by linarith) (by linarith)
      (by linarith) (by simpa [sub_eq_add_neg] using hvarMinus)
      (by convert hcMinus using 1 <;> ring)
    simpa [E, sub_eq_add_neg] using h
  have hsplit : q-(1-z)/2 = (1-q)*(-(1-z)/2)+q*((1+z)/2) := by ring
  have hab : |q-(1-z)/2| ≤ (1-q)*((1-z)/2)+q*((1+z)/2) := by
    rw [hsplit]
    have h := abs_add_le ((1-q)*(-(1-z)/2)) (q*((1+z)/2))
    have ha : |(-(1-z)/2)| = (1-z)/2 := by
      rw [abs_of_nonpos (by linarith)]
      ring
    simpa only [abs_mul, abs_of_nonneg hq₁, abs_of_nonneg (sub_nonneg.mpr hq₂),
      ha, abs_of_nonneg (show (0 : ℝ) ≤ (1+z)/2 by linarith)] using h
  change |q-(1-z)/2| *E ≤ _
  refine (mul_le_mul_of_nonneg_right hab hE).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hq₂)
  have h₂ := mul_le_mul_of_nonneg_left (show (1+z)*E ≤ (9/4 : ℝ)*(b+a) from hp) hq₁
  nlinarith only [h₁, h₂]

/-- Finite expectation against nonnegative unit weights. -/
def expectation {ι : Type*} (s : Finset ι) (p f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i*f i

private theorem inverse_bounds {y : ℝ} (hy : 1 ≤ |y|) : -1 ≤ y⁻¹ ∧ y⁻¹ ≤ 1 := by
  apply abs_le.mp
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ hy

/-- Exact finite moment inequalities used at the two endpoint values of the pivot. -/
theorem reciprocal_moment_inputs {ι : Type*} (s : Finset ι) (p Y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (htotal : ∑ i ∈ s, p i = 1)
    (hY : ∀ i ∈ s, 1 ≤ |Y i|) :
    let a := expectation s p Y
    let b := expectation s p (fun i ↦ Y i ^ 2)
    let z := expectation s p (fun i ↦ (Y i)⁻¹)
    (-1 ≤ z ∧ z ≤ 1) ∧ |a| ≤ b ∧
      (1+z)*max 1 (a^2) ≤ b+a ∧ (1-z)*max 1 (a^2) ≤ b-a ∧
      (a-1)^2 ≤ (1-z)*(b-a) ∧ (a+1)^2 ≤ (1+z)*(b+a) := by
  dsimp only
  let a := expectation s p Y
  let b := expectation s p (fun i ↦ Y i^2)
  let z := expectation s p (fun i ↦ (Y i)⁻¹)
  have hYe (i : ι) (hi : i ∈ s) : Y i ≠ 0 := by
    intro h
    have hh := hY i hi
    norm_num [h] at hh
  have hY₂ (i : ι) (hi : i ∈ s) : 1 ≤ Y i^2 := by
    have h := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) (hY i hi)
    simpa only [← pow_two, one_pow, sq_abs] using h
  have hbasic (e : ℝ) (he : e = 1 ∨ e = -1) :
      0 ≤ 1+e*z ∧ 0 ≤ b+e*a ∧
        (1+e*z)*max 1 (a^2) ≤ b+e*a ∧
        (a-e)^2 ≤ (1-e*z)*(b-e*a) := by
    have hweight (i : ι) (hi : i ∈ s) : 0 ≤ 1+e*(Y i)⁻¹ := by
      have h := inverse_bounds (hY i hi)
      rcases he with rfl | rfl <;> linarith [h.1, h.2]
    have hweight' (i : ι) (hi : i ∈ s) : 0 ≤ 1-e*(Y i)⁻¹ := by
      have h := inverse_bounds (hY i hi)
      rcases he with rfl | rfl <;> linarith [h.1, h.2]
    have hs₁ : (∑ i ∈ s, p i*(1+e*(Y i)⁻¹)) = 1+e*z := by
      simp_rw [mul_add, mul_one, mul_left_comm (p _) e, Finset.sum_add_distrib,
        ← Finset.mul_sum, htotal]
      rfl
    have hs₂ : (∑ i ∈ s, p i*(Y i^2+e*Y i)) = b+e*a := by
      simp_rw [mul_add, mul_left_comm (p _) e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have h₀ : 0 ≤ 1+e*z := hs₁ ▸ Finset.sum_nonneg (fun i hi ↦ mul_nonneg (hp i hi) (hweight i hi))
    have h₁ : 1+e*z ≤ b+e*a := by
      rw [← hs₁, ← hs₂]
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      have hh := mul_le_mul_of_nonneg_right (hY₂ i hi) (hweight i hi)
      have heq : Y i^2*(1+e*(Y i)⁻¹)=Y i^2+e*Y i := by
        field_simp [hYe i hi]
      simpa only [one_mul, heq] using hh
    have hsquares : (∑ i ∈ s, p i*((Y i-a)^2*(1-e*(Y i)⁻¹))) =
        b+e*a-(1+e*z)*a^2 := by
      have hl (i : ι) (hi : i ∈ s) :
          p i*((Y i-a)^2*(1-e*(Y i)⁻¹)) =
          p i*(Y i^2)+(e*(-1)-2*a)*(p i*Y i) +
            (a^2+2*e*a)*p i-(e*a^2)*(p i*(Y i)⁻¹) := by
        field_simp [hYe i hi]
        <;> ring
      rw [Finset.sum_congr rfl hl]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htotal]
      change b + (e*(-1)-2*a)*a + (a^2+2*e*a)*1 - e*a^2*z = _
      ring
    have h₂ : (1+e*z)*a^2 ≤ b+e*a := by
      have hnon : 0 ≤ ∑ i ∈ s, p i*((Y i-a)^2*(1-e*(Y i)⁻¹)) :=
        Finset.sum_nonneg (fun i hi ↦
        mul_nonneg (hp i hi) (mul_nonneg (sq_nonneg _) (hweight' i hi)))
      rw [hsquares] at hnon
      exact sub_nonneg.mp hnon
    have hc : (a-e)^2 ≤ (1-e*z)*(b-e*a) := by
      let f (i : ι) := p i*(1-e*(Y i)⁻¹)
      let g (i : ι) := p i*(Y i^2-e*Y i)
      let r (i : ι) := p i*(Y i-e)
      have hfg (i : ι) (hi : i ∈ s) : g i = f i*Y i^2 := by
        dsimp [f, g]
        field_simp [hYe i hi]
        <;> ring
      have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (f := f) (g := g) (r := r)
        (fun i hi ↦ mul_nonneg (hp i hi) (hweight' i hi))
        (fun i hi ↦ by rw [hfg i hi]; exact mul_nonneg (mul_nonneg (hp i hi)
          (hweight' i hi)) (sq_nonneg _))
        (fun i hi ↦ by
          rw [hfg i hi]
          dsimp [r, f]
          apply le_of_eq
          field_simp [hYe i hi]
          <;> ring)
      have hf : (∑ i ∈ s, f i) = 1-e*z := by
        simp_rw [f, mul_sub, mul_one, mul_left_comm (p _) e, Finset.sum_sub_distrib,
          ← Finset.mul_sum, htotal]
        rfl
      have hg : (∑ i ∈ s, g i) = b-e*a := by
        simp_rw [g, mul_sub, mul_left_comm (p _) e, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      have hr : (∑ i ∈ s, r i) = a-e := by
        simp_rw [r, mul_sub, mul_comm (p _) e, Finset.sum_sub_distrib, ← Finset.mul_sum,
          htotal, mul_one]
        rfl
      rwa [hf, hg, hr] at hh
    exact ⟨h₀, h₀.trans h₁, by rw [mul_max_of_nonneg _ _ h₀, mul_one]; exact max_le h₁ h₂, hc⟩
  have hp₁ := hbasic 1 (Or.inl rfl)
  have hm₁ := hbasic (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add] at hp₁ hm₁
  exact ⟨⟨by linarith [hp₁.1], by linarith [hm₁.1]⟩,
    abs_le.mpr ⟨by linarith [hp₁.2.1], by linarith [hm₁.2.1]⟩,
    hp₁.2.2.1, hm₁.2.2.1, hp₁.2.2.2, hm₁.2.2.2⟩

end SPR.General.RadiusBound
