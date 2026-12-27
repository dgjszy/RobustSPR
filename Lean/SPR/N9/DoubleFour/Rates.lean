import SPR.N9.DoubleFour.Width

/-!
# One variance estimate for each of the two slopes
-/

namespace SPR.N9.DoubleFour

noncomputable section


open Set

private theorem upper {f h : ℝ → ℝ} {x y z : ℝ} (hxy : x < y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (h t) t) (hc : ∀ t ∈ Ioo x y, h t < z) :
    f y - f x < (y - x)*z := by
  have hf : ContinuousOn f (Icc x y) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f h hxy hf
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
  rw [mul_comm,← div_lt_iff₀ (sub_pos.mpr hxy),← he]
  exact hc t ht

namespace Width
variable (F : Width) {x u v b c : ℝ}

theorem share (hx : 0 < x) : x * F.line x < 1 := by
  rw [mul_comm]
  exact (lt_div_iff₀ hx).mp (F.bounds hx).2

theorem ordinary (hx : 0 < x) : x^2 * F.accel x ≤ 9/4 := by
  have h := pow_le_pow_left₀ (mul_nonneg hx.le (F.bounds hx).1) (F.share hx).le 2
  have e : x^2*(1/x^2) = 1 := mul_one_div_cancel (pow_ne_zero 2 hx.ne')
  unfold accel
  linarith only [h,e,F.second hx,sq_nonneg (x*F.logW x-3/2)]

theorem weighted (hx : 0 < x) (hp : 0 ≤ b) (hb : b ≤ x) :
    x * (F.rate x + (x-b)*F.accel x) ≤ 5 := by
  have h := mul_nonneg hx.le (F.bounds hx).1
  have h₁ : x*F.rate x ≤ 5 := by
    unfold rate
    linarith only [h,F.first hx,mul_one_div_cancel hx.ne']
  have h₂ : x*F.rate x + x^2*F.accel x ≤ 4 := by
    unfold rate accel
    linarith only [F.second hx,mul_one_div_cancel hx.ne',
      mul_one_div_cancel (pow_ne_zero 2 hx.ne'),sq_nonneg (x*F.logW x-2),
      mul_le_mul_of_nonneg_left (F.share hx).le h]
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hb),hb]

theorem diff (hc : 0 < c) (hu : c < u) (hv : u < v) :
    F.rate v - F.rate u < (v-u)*(9/(4*c^2)) := by
  refine upper (h := F.accel) hv (fun x hx ↦ F.deriv ((hc.trans hu).trans_le hx.1)) ?_
  intro x hx
  have hh := hu.trans hx.1
  have he := hc.trans hh
  apply (mul_lt_mul_iff_right₀ (pow_pos he 2)).mp
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (F.ordinary he) (sq_nonneg c),
    pow_lt_pow_left₀ hh hc.le (by decide : 2 ≠ 0)]

theorem paid (hb : 0 < b) (hc : b < c) (hu : c < u) (hv : u < v) :
    (v-b)*F.rate v - (u-b)*F.rate u < (v-u)*(5/c) := by
  refine upper (f := fun x ↦ (x-b)*F.rate x) (h := fun x ↦ F.rate x+(x-b)*F.accel x)
    hv ?_ ?_
  · intro x hx
    simpa only [one_mul] using! ((hasDerivAt_id' x).sub_const b).mul
      (F.deriv (((hb.trans hc).trans hu).trans_le hx.1))
  intro x hx
  have hh := hu.trans hx.1
  have h₁ := hc.trans hh
  have h₂ := hb.trans h₁
  rw [lt_div_iff₀ (hb.trans hc)]
  apply (mul_lt_mul_iff_right₀ h₂).mp
  linarith only [mul_le_mul_of_nonneg_right (F.weighted h₂ hb.le h₁.le) (hb.trans hc).le,hh]

end Width

end
end SPR.N9.DoubleFour

