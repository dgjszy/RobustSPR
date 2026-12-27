import SPR.General.RadiusBound.BernsteinData

/-!
# Strict and uniform bounds for the single rational test

The signs come from the complete dyadic certificates. The two sloping
constraints have a common positive margin. The reciprocal chart covers
both outer rays and proves the two exact boundary identities.
-/
namespace SPR.General.RadiusBound.RationalTest

open IntPoly Complex

section

attribute [local irreducible] test0 formula0 slope

/-- The lower edge of the triangle bounds the imaginary component. -/
theorem imaginary_floor (v : ℝ) : 0 ≤ (slope v).im + 1847/1000 := by
  have h :=
    (test0_pos v).trans_eq ((congrArg (eval v) test0_identity).trans (eval_formula0 v))
  exact (pos_of_mul_pos_right h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) (q16_pos v).le)).le

end

private theorem scale_bound (v : ℝ) :
    ((v+1)^2+1)^16 ≤ (2 : ℝ)^16*(1+|v|)^32 := by
  have hA : |v+1| ≤ 1+|v| := by simpa [add_comm] using abs_add_le v (1 : ℝ)
  have hB : 0 ≤ 1+|v| := by positivity
  have hC : (v+1)^2 ≤ (1+|v|)^2 := by
    have h := mul_self_le_mul_self (abs_nonneg _) hA
    simpa only [← pow_two, sq_abs] using h
  have hD : 1 ≤ (1+|v|)^2 := by nlinarith only [abs_nonneg v, sq_nonneg |v|]
  have he : (v+1)^2+1 ≤ 2*(1+|v|)^2 := by linarith only [hC, hD]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (v+1)^2+1) he 16
  rw [mul_pow, ← pow_mul] at hh
  exact hh

set_option maxHeartbeats 1500000 in
-- The arithmetic simplifier sees the fixed positive coefficient scale.
/-- The same strict slack works on the whole real line for both sloping sides. -/
theorem uniform_triangle_margin :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ v : ℝ,
      (slope v).re + (5/4)*((slope v).im+1847/1000) ≤ 131/50-d ∧
      -(slope v).re + (4/5)*((slope v).im+1847/1000) ≤ 131/50-d := by
  obtain ⟨m₁, hm₁, hL⟩ := test1_lower_bound
  obtain ⟨m₂, hm₂, hR⟩ := test2_lower_bound
  let A : ℝ := 5000*(denominator : ℝ)*2^16
  have hA : 0 < A := by norm_num [A, denominator]
  let d := min 1 ((min m₁ m₂)/A)
  have hd : 0 < d := lt_min zero_lt_one (div_pos (lt_min hm₁ hm₂) hA)
  refine ⟨d, hd, min_le_left _ _, fun v ↦ ?_⟩
  have hpow : 0 < (1+|v|)^32 := by positivity
  have hmin : d*A ≤ min m₁ m₂ := (le_div_iff₀ hA).mp (min_le_right _ _)
  have h₁ : d*A ≤ m₁ := hmin.trans (min_le_left _ _)
  have h₂ : d*A ≤ m₂ := hmin.trans (min_le_right _ _)
  have hQ := scale_bound v
  have hD : 0 < (denominator : ℝ) := by norm_num [denominator]
  let L : ℝ := (denominator : ℝ)*((v+1)^2+1)^16
  have hLpos : 0 < L := mul_pos hD (pow_pos (by positivity) _)
  have hscale : 5000*L ≤ A*(1+|v|)^32 := by
    have h := mul_le_mul_of_nonneg_left hQ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5000) hD.le)
    dsimp [L, A]
    nlinarith only [h]
  have hscale₁ : 4000*L ≤ A*(1+|v|)^32 := by linarith only [hscale, hLpos]
  have hp₁ := hL v
  have hp₂ := hR v
  rw [test1_identity, eval_formula1, q16_eval] at hp₁
  rw [test2_identity, eval_formula2, q16_eval] at hp₂
  have h₁' := mul_le_mul_of_nonneg_right h₁ hpow.le
  have h₂' := mul_le_mul_of_nonneg_right h₂ hpow.le
  have hs₁ := mul_le_mul_of_nonneg_left hscale₁ hd.le
  have hs₂ := mul_le_mul_of_nonneg_left hscale hd.le
  have hm₁' : d*(4000*L) ≤ 4000*L*
      (131/50-(slope v).re-(5/4)*((slope v).im+1847/1000)) := by
    change m₁*(1+|v|)^32 ≤ 4000*L*_ at hp₁
    nlinarith only [h₁', hs₁, hp₁]
  have hm₂' : d*(5000*L) ≤ 5000*L*
      (131/50+(slope v).re-(4/5)*((slope v).im+1847/1000)) := by
    change m₂*(1+|v|)^32 ≤ 5000*L*_ at hp₂
    nlinarith only [h₂', hs₂, hp₂]
  have hn₁ := le_of_mul_le_mul_right
    (show d*(4000*L) ≤ (131/50-(slope v).re-(5/4)*((slope v).im+1847/1000))*(4000*L) by
      simpa only [mul_comm (4000*L)] using hm₁') (mul_pos (by norm_num) hLpos)
  have hn₂ := le_of_mul_le_mul_right
    (show d*(5000*L) ≤ (131/50+(slope v).re-(4/5)*((slope v).im+1847/1000))*(5000*L) by
      simpa only [mul_comm (5000*L)] using hm₂') (mul_pos (by norm_num) hLpos)
  exact ⟨by linarith only [hn₁], by linarith only [hn₂]⟩

private theorem reciprocal_identity (t : ℝ) :
    (1-t^2)*eval t test3 =
      (denominator : ℝ)*((1+t)^2+t^2)^15*((test (chart (1+t) t)).re-t) := by
  have h := congrArg (eval t) test3_identity
  rw [eval_formula3Numerator, eval_mul] at h
  have hpoly : eval t [1, 0, -1] = 1-t^2 := by simp; ring
  rwa [hpoly] at h

private theorem chart_scale (k a d : ℝ) (hk : k ≠ 0) (h : a ^ 2+d^2 ≠ 0) :
    chart (k*a) (k*d) = chart a d := by
  have hC : ((a^2+d^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  unfold chart
  push_cast
  rw [show (k : ℂ)*a-I*((k : ℂ)*d) = (k : ℂ)*(a-I*d) by ring, mul_pow]
  rw [show ((k : ℂ)*a)^2+((k : ℂ)*d)^2 = (k : ℂ)^2*((a : ℂ)^2+(d : ℂ)^2) by ring]
  apply mul_div_mul_left _ _ (pow_ne_zero _ hkC)

private theorem reciprocal_chart {v : ℝ} (hv : v ≠ 0) :
    cayley v = chart (1+v⁻¹) v⁻¹ := by
  have h : (v+1)^2+(1 : ℝ)^2 ≠ 0 := by positivity
  have he := chart_scale (v⁻¹) (v+1) 1 (inv_ne_zero hv) h
  rw [show v⁻¹*(v+1)=1+v⁻¹ by field_simp [hv], mul_one, ← cayley_eq_chart] at he
  exact he.symm

/-- The primitive dominates the oriented reciprocal trace on both closed outer rays. -/
theorem exterior_majorant {v : ℝ} (hv : 1 ≤ |v|) :
    v⁻¹-v ≤ (primitive v).re := by
  have hv0 : v ≠ 0 := by intro h; norm_num [h] at hv
  have ht : |v⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hv
  let t := v⁻¹
  have hz : 0 ≤ 1-t^2 := by
    have h := mul_self_le_mul_self (abs_nonneg t) ht
    simpa only [← pow_two, sq_abs, one_pow, sub_nonneg] using h
  have hT := test3_pos (abs_le.mp ht).1 (abs_le.mp ht).2
  have hD : 0 < (denominator : ℝ) := by norm_num [denominator]
  have hQ : 0 < (1+t)^2+t^2 := by nlinarith only [sq_nonneg (2*t+1)]
  have hn := mul_nonneg hz hT.le
  rw [reciprocal_identity, ← reciprocal_chart hv0] at hn
  have h := nonneg_of_mul_nonneg_right hn (mul_pos hD (pow_pos hQ _))
  simp only [primitive, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  change 0 ≤ (test (cayley v)).re-v⁻¹ at h
  linarith only [h]

/-- At (v=pm1) the primitive has real part zero, on the original scale. -/
theorem primitive_endpoints : (primitive 1).re = 0 ∧ (primitive (-1)).re = 0 := by
  have key (v : ℝ) (hv : v = 1 ∨ v = -1) : (primitive v).re = 0 := by
    have hv0 : v ≠ 0 := by rcases hv with rfl | rfl <;> norm_num
    have h₁ : 1-(v⁻¹)^2 = 0 := by rcases hv with rfl | rfl <;> norm_num
    have h₂ : v⁻¹ = v := by rcases hv with rfl | rfl <;> norm_num
    have he := reciprocal_identity v⁻¹
    rw [h₁, zero_mul, ← reciprocal_chart hv0, h₂] at he
    have hD : 0 < (denominator : ℝ) := by norm_num [denominator]
    have hQ : 0 < (1+v)^2+v^2 := by nlinarith only [sq_nonneg (2*v+1)]
    have hz := (mul_eq_zero.mp he.symm).resolve_left (mul_pos hD (pow_pos hQ _)).ne'
    simp only [primitive, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith only [hz]
  exact ⟨key 1 (Or.inl rfl), key (-1) (Or.inr rfl)⟩

end SPR.General.RadiusBound.RationalTest
