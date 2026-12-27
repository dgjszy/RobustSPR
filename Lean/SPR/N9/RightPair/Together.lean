import SPR.N9.RightPair.Newton

/-!
# One coefficient estimate replaces the full parameter family
-/
namespace SPR.N9.RightPair
noncomputable section

variable {d h V M c i I B C : ℝ}

/-- Price both lower terms at once using the zero constant of the reverse width.
The parameters B and C are the first divided difference and the value at α. -/
theorem together (hd : 0 < d) (hh : 0 < h) (hm : 0 < M)
    (hv : M ≤ V) (hc : 0 < c)
    (hi : 0 ≤ I) (hb : 0 ≤ B) (he : 0 ≤ C) (hbc : C ≤ (i-I)*B) :
    (V+i)*(B*c+C*last d h V M c I) ≤
      V*(c+i*last d h V M c 0)*(B+C/(V+I)) := by
  have hV := hm.trans_le hv
  have hp := add_pos_of_pos_of_nonneg hV hi
  have hz := last_zero hd hh hm hv hc
  have hw := last_shift hd hh hm hv hc hi
  have hr : C ≤ i*B := hbc.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hi) hb)
  by_cases hx : i < 0
  · have hu : B = 0 := by
      by_contra h
      exact (mul_neg_of_neg_of_pos hx (lt_of_le_of_ne hb (Ne.symm h))).not_ge (he.trans hr)
    rw [hu,mul_zero] at hr
    simp [hu,le_antisymm hr he]
  have h₀ := le_of_not_gt hx
  have h₁ : V*C ≤ (V+I)*(i*B) :=
    (mul_le_mul_of_nonneg_left hr hV.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hi) (he.trans hr))
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm (V+I) (V*_ : ℝ),mul_add (V+I) B,mul_div_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg (add_pos_of_pos_of_nonneg hV h₀).le he),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hz.le)]

end
end SPR.N9.RightPair
