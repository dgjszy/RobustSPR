import SPR.N9.ProjectedGap.Lift

/-!
# Removing the fourth - band roots and the root beyond the sixth contact

The rebate is computed at a larger companion pole. Monotonicity is
one - sided even when the positive part vanishes.
-/
namespace SPR.N9.ProjectedGap
noncomputable section
open GapCost
variable {D I V T H X S Y G M : ℝ}

/-- This function uses only distances from the first contact. -/
def loss (D S H T : ℝ) := rebate (D * (D - S)) ((H - D) * (T - D))

theorem scale_rebate {A B : ℝ} (hd : 0 < D) :
    D * rebate A B = rebate (D * A) (D * B) := by
  have hp := Real.sqrt_nonneg D
  unfold rebate
  rw [Real.sqrt_mul hd.le, Real.sqrt_mul hd.le,← mul_sub,
    show max 0 (Real.sqrt D * (Real.sqrt A - Real.sqrt B)) =
      Real.sqrt D * max 0 (Real.sqrt A - Real.sqrt B) by
        rw [mul_max_of_nonneg _ _ hp, mul_zero],
    mul_pow, Real.sq_sqrt hd.le]

theorem rebate_mono {a b c d : ℝ} (ha : a ≤ c) (hb : d ≤ b) :
    rebate a b ≤ rebate c d := by
  apply pow_le_pow_left₀ (le_max_left ..)
  exact max_le_max le_rfl (sub_le_sub (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb))

theorem projected (hv : 0 < V) (hd : V < D) (hx : D < X) (hy : X < Y)
    (hh : X < H)
    (he : T * (D - V) < D * (X - V))
    (hp : Real.sqrt 3 / 2 * ((H - V) * (Y - V) / (D - V) -
      rebate (D - S) ((H - D) * (Y - D) / (D - V))) * D < M * H * Y) :
    Real.sqrt 3 / 2 * (T * (H - V) - loss D S H T) < M * H * X := by
  have h₀ := hv.trans hd
  have h₁ := h₀.trans hx
  have h₂ := h₁.trans hy
  have h₃ := sub_pos.mpr hd
  obtain ⟨hA, hB⟩ := boost hv hd hx hy he
  have ha : (H - D) * (T - D) ≤ D * ((H - D) * (Y - D) / (D - V)) := by
    rw [← mul_div_assoc, le_div_iff₀ h₃]
    linarith only [mul_lt_mul_of_pos_left hA (sub_pos.mpr (hx.trans hh))]
  have hr : D * rebate (D - S) ((H - D) * (Y - D) / (D - V)) ≤ loss D S H T := by
    rw [scale_rebate h₀]
    exact rebate_mono le_rfl ha
  have hw := mul_le_mul hr hy.le h₁.le
    (by unfold loss rebate; positivity : 0 ≤ loss D S H T)
  have ht : T * (H - V) * Y < D * ((H - V) * (Y - V) / (D - V)) * X := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, lt_div_iff₀ h₃]
    linarith only [mul_lt_mul_of_pos_right hB (sub_pos.mpr (hd.trans (hx.trans hh)))]
  apply lt_of_mul_lt_mul_right _ h₂.le
  have hj : T * (H - V) * Y - loss D S H T * Y <
      D * ((H - V) * (Y - V) / (D - V)) * X -
        D * rebate (D - S) ((H - D) * (Y - D) / (D - V)) * X := by
    linarith only [ht, hw]
  have hk := mul_lt_mul_of_pos_left hj
    (by positivity : 0 < Real.sqrt 3 / 2)
  linarith only [hk, mul_lt_mul_of_pos_right hp h₁]

end
end SPR.N9.ProjectedGap
