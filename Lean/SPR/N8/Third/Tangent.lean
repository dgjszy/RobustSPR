import SPR.N8.Third.Gap
import SPR.N8.Middle.Width
import SPR.N8.Early.Price

/-!
# First order at the 22 contacts

The upper spectrum is nonnegative and vanishes at both early cuts.
Use only the first tangent and the two values, with the full quartic
width in the reciprocal chart. The affine remainder is allowed zero
constant term.
-/

namespace SPR.N8.Third

open Polynomial Early Middle Set

noncomputable section

variable {Y F E H : ℝ[X]} {a b u v p q r w m d : ℝ}

theorem width_tangent (he : Width E) (ha : 0 < a) (hb : 0 < b) :
    E.eval a + (b-a)*E.derivative.eval a ≤ E.eval b := by
  have hd := he.degree
  have hd' := E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.natDegree < 5 by omega),
    eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show E.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have hh := sq_nonneg (b-a)
  have h₂ := mul_nonneg hh (he.coeff 2)
  have h₃ := mul_nonneg (mul_nonneg hh (he.coeff 3)) (show 0 ≤ b+2*a by positivity)
  have h₄ := mul_nonneg (mul_nonneg hh (he.coeff 4)) (show 0 ≤ b^2+2*a*b+3*a^2 by positivity)
  linarith only [h₂,h₃,h₄]

/-- The product of the three squares with the affine quotient. -/
def full (m d w u v t : ℝ) := (m*t+d)*(w-t)^2*(u-t)^2*(v-t)^2

theorem Readings.sub (f : Readings Y F E H a b u v p q r w m d) (t : ℝ) :
    full m d w u v t - triple p q r t * E.eval t = H.eval t * ((t-a)*(t-b))^2 := by
  have hl := f.lower t
  unfold full
  unfold tail at hl
  linarith only [hl,f.upper t]

theorem Readings.equal (f : Readings Y F E H a b u v p q r w m d)
    {t : ℝ} (ht : t = a ∨ t = b) :
    full m d w u v t = triple p q r t * E.eval t := by
  have he := f.sub t
  rcases ht with rfl | rfl <;> simpa [sub_eq_zero] using he

private theorem affine_deriv (h : 0 < m * a + d) :
    HasDerivAt (fun t ↦ m*t+d) ((m*a+d)*(m/(m*a+d))) a := by
  rw [mul_div_cancel₀ _ h.ne']
  simpa using ((hasDerivAt_id' a).const_mul m).add_const d

/-- Express the log tangent as a relation among normalized gaps. -/
theorem Readings.tangent (f : Readings Y F E H a b u v p q r w m d)
    (h : Order a b u v p q r w) (he : Width E) :
    (b-a)*(m/(m*a+d)) =
      2*(fraction a b u + fraction a b v + fraction a b w) -
      fraction a b p - fraction a b q - fraction a b r + (b-a)*slope E a := by
  have hp := h.ab.trans h.bp
  have hu := hp.trans h.pu
  have hv := hu.trans h.uv
  have hq := hv.trans h.vq
  have hr := hq.trans h.qr
  have hw := hr.trans h.rw
  have hm := add_pos_of_pos_of_nonneg (mul_pos f.leading h.start) f.constant
  have hE := he.pos _ h.start
  have hd₁ := normalized_deriv_mul (affine_deriv hm)
    (normalized_deriv_gap_sq a w (sub_pos.mpr hw).ne')
  have hd₂ := normalized_deriv_mul hd₁ (normalized_deriv_gap_sq a u (sub_pos.mpr hu).ne')
  have hd₃ := normalized_deriv_mul hd₂ (normalized_deriv_gap_sq a v (sub_pos.mpr hv).ne')
  have hg₁ := normalized_deriv_mul (normalized_deriv_gap a p (sub_pos.mpr hp).ne')
    (normalized_deriv_gap a q (sub_pos.mpr hq).ne')
  have hg₂ := normalized_deriv_mul hg₁ (normalized_deriv_gap a r (sub_pos.mpr hr).ne')
  have hg₃ : HasDerivAt (fun t ↦ E.eval t) (E.eval a * slope E a) a := by
    unfold Middle.slope
    rw [mul_div_cancel₀ _ hE.ne']
    exact E.hasDerivAt a
  have hn := normalized_deriv_mul hg₂ hg₃
  have hh : IsLocalMin (fun t ↦ full m d w u v t - triple p q r t * E.eval t) a := by
    filter_upwards [Ioi_mem_nhds h.start] with t ht
    rw [f.sub,f.sub,sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (f.nonneg _ ht) (sq_nonneg _)
  have hd := hh.hasDerivAt_eq_zero (hd₃.sub hn)
  have h₀ : 0 < triple p q r a :=
    mul_pos (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)) (sub_pos.mpr hr)
  have hc := f.equal (Or.inl (rfl : a = a))
  unfold full triple at hc
  rw [hc] at hd
  apply mul_left_cancel₀ (mul_pos h₀ hE).ne'
  unfold fraction triple
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [congrArg (fun t : ℝ ↦ (b-a)*t) hd]

end
end SPR.N8.Third
