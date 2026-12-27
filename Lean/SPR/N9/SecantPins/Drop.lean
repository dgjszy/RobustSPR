import SPR.N9.SecantPins.Derivative

/-!
# A quadratic bound measured at the intervening true root
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem decline {t : ℝ} (ht : t ∈ Ioo C.K C.v) :
    portion C t * speed C t < (C.v-t)*height C := by
  have hh := bounded C ⟨((uK C).trans ht.1).le,ht.2.le⟩
  exact (mul_lt_mul_of_pos_left (height_bound C ht) hh.1).trans_le
    (mul_le_of_le_one_left (mul_pos (sub_pos.mpr ht.2) (height_pos C)).le hh.2)

/-- Compare the ratio to the parabola tangent at v. -/
theorem drop :
    2*(1-portion C C.K) < (C.v-C.K)^2 * height C := by
  let f : ℝ → ℝ := fun t => 2*portion C t + (C.v-t)^2 * height C
  let g : ℝ → ℝ := fun t => 2*(portion C t*speed C t - (C.v-t)*height C)
  have hd (t : ℝ) (ht : t ∈ Icc C.K C.v) : HasDerivAt f (g t) t := by
    have h := portion_rate C ⟨(uK C).le.trans ht.1,ht.2⟩
    convert (h.const_mul 2).add ((((hasDerivAt_id' t).const_sub C.v).pow 2).mul_const
      (height C)) using 1
    unfold g
    ring
  have hf : ContinuousOn f (Icc C.K C.v) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g C.Kv hf
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hg : g t < 0 := mul_neg_of_pos_of_neg two_pos (sub_neg.mpr (decline C ht))
  rw [he,div_neg_iff] at hg
  have h := hg.resolve_left (fun e => C.Kv.asymm (sub_neg.mp e.2))
  unfold f at h
  rw [full] at h
  linarith only [h.1]

/-- Necessary condition for both single-end orientations using only the true axes,
the later inner pin and the pin after the third band. -/
theorem curvature :
    2*(C.F false).eval C.K <
      (C.v-C.K)^2 * height C * (C.F true).eval C.K := by
  have ht : C.K ∈ Icc C.u C.v := ⟨(uK C).le,C.Kv.le⟩
  have h := big_pos C ht
  rw [big,actual,C.Hplus,sub_self,mul_zero,zero_mul,mul_zero,mul_zero,zero_add] at h
  have hp := pos_of_mul_pos_right h (high_pos C ht).le
  rw [← at_K,← mul_assoc]
  exact mul_lt_mul_of_pos_right (drop C) hp

end
end SPR.N9.SecantPins
