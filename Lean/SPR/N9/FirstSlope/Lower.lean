import SPR.N9.FirstSlope.Terminal

/-!
# A bound that remains informative as the second weak root tends to z

Use the same high price in the fifth payment and in the peak loss.
-/

noncomputable section
namespace SPR.N9.FirstSlope
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem compare {u : ℝ} (hu : 0 ≤ u) (hc : u ≤ lowRatio M) :
    (1 - inverseMax M) * h M < P M * (1 - floor M u) :=
  (loss M).trans (mul_lt_mul_of_pos_left
    (sub_lt_sub_left ((mono M hu hc).trans_lt (floor_lt M)) 1) (P_pos M))

theorem direct : bill M < inverseMax M := by
  have hp := P_pos M
  have hh := (Pz M).trans ((zl M).trans (lh M))
  have hb : bill M < 1 := by
    obtain ⟨p⟩ := Secant.exists_peak M
    exact (upper p).trans (sub_lt_self _ (mul_pos (left p) p.xp))
  apply lt_of_mul_lt_mul_right _ (hp.trans hh).le
  linarith only [loss M,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hb)]

theorem fifth :
    z M - e M < z M * lowRatio M * (1 + EarlyCharge.price M) := by
  have hc := sub_pos.mpr ((RiseData.cs M).trans (sz M))
  have ht := mul_pos (mul_pos (sub_pos.mpr (sz M)) (RootFee.rp M))
    (add_pos_of_pos_of_nonneg one_pos (EarlyCharge.price_nonneg M))
  rw [lowRatio,← mul_div_assoc,div_mul_eq_mul_div,lt_div_iff₀ hc]
  linarith only [ThirdFloor.simple_fifth M,ht]

theorem basic :
    (z M - e M) / (z M * (1 + EarlyCharge.price M)) < lowRatio M := by
  rw [div_lt_iff₀ (mul_pos (RiseData.zp M)
    (add_pos_of_pos_of_nonneg one_pos (EarlyCharge.price_nonneg M)))]
  linarith only [fifth M]

/-- A price-free lower bound, stated without cancelling positive factors. -/
theorem uniform :
    17 * (z M - R M) * (z M + P M) * (z M - e M) * P M <
      17 * inverseMax M * z M * P M * (z M ^ 2 + P M * (z M - e M)) +
        12 * z M ^ 4 := by
  have hz := RiseData.zp M
  have hp := P_pos M
  have he := sub_pos.mpr (RootFee.ze M)
  have hh := add_pos_of_pos_of_nonneg one_pos (EarlyCharge.price_nonneg M)
  have ht := (mono M (div_pos he (mul_pos hz hh)).le (basic M).le).trans_lt
    ((floor_lt M).trans (direct M))
  have hv := add_pos hz (mul_pos hp (div_pos he (mul_pos hz hh)))
  unfold floor at ht
  rw [← mul_div_assoc,div_lt_iff₀ hv] at ht
  field_simp at ht
  linarith only [mul_lt_mul_of_pos_right ht hp,mul_lt_mul_of_pos_right
    (ThirdFloor.price_cap M) (pow_pos hz 3)]

end SPR.N9.FirstSlope
end
