import SPR.N9.FifthGain.Right

/-!
# Shift the third row to the earlier true pole

The gain need not be monotone. We move its product with the distance
to the pole and keep the exact compensating factor in the other quotient.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem tilt_both {x y : ℝ} (h : x < y) (hy : y < K M) :
    V M y * (K M - y) < V M x * (K M - x) := by
  have hd := hy.trans ((E M).kg.trans (E M).gd)
  have hp := ratio_step h hd (E M).dn
  have hs := chain (show 0 < γ M - y ∧ γ M - y < γ M - x from
    ⟨sub_pos.mpr (hy.trans (E M).kg),sub_lt_sub_left h _⟩) hp
  rw [peeled M hy,peeled M (h.trans hy)]
  exact mul_lt_mul_of_pos_left hs.2 (div_pos (E M).μp (E M).κp)

theorem shift_gap (ht : lifted M) :
    (s M - P M) * (z M - u M) < (z M - s M) * (K M - P M) := by
  have hz := sub_pos.mpr (sz M)
  have h₁ : s M - P M < z M - s M := by
    apply lt_of_mul_lt_mul_right _ (E M).ip.le
    linarith only [harmonic M ht,mul_pos hz (sub_pos.mpr (E M).si)]
  exact mul_lt_mul h₁ (by linarith only [show z M < K M from (E M).ik,Pu M])
    (sub_pos.mpr (uz M)) hz.le

theorem shift_curve (ht : lifted M) :
    z M * (s M - u M) * (K M - P M) <
      c M * (z M - u M) * (K M - u M) := by
  have hz : 0 < z M := (E M).ip
  have hk := sub_pos.mpr (uK M)
  have hu := sub_pos.mpr (uz M)
  have he : (s M - u M) * ((z M - P M) * (K M - P M)) <
      (s M - P M) * ((z M - u M) * (K M - u M)) := by
    linarith only [mul_lt_mul_of_pos_right (shift_gap M ht) (sub_pos.mpr (Pu M))]
  have hp : 0 < z M - P M := sub_pos.mpr (E M).si
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [mul_lt_mul_of_pos_left he hz,
    mul_lt_mul_of_pos_right (gap_low M ht) (mul_pos hu hk)]

theorem shifted_row (ht : lifted M) :
    z M * (u M - c M) < c M * (u M - R M) * V M (P M) := by
  have hz : 0 < z M := (E M).ip
  have hk := sub_pos.mpr ((Pu M).trans (uK M))
  have hu := sub_pos.mpr (uz M)
  have hr := sub_pos.mpr (Ru M)
  have hc := (b_pos M).trans (bc M)
  apply lt_of_mul_lt_mul_right _ (mul_pos hu hk).le
  linarith only [mul_lt_mul_of_pos_right (third_short M ht) (mul_pos hz hk),
    mul_lt_mul_of_pos_right (shift_curve M ht) (mul_pos hr (gain_pos M (uK M))),
    mul_lt_mul_of_pos_left (tilt_both M (Pu M) (uK M)) (mul_pos (mul_pos hc hu) hr)]

/-- The true pole reads a finite price even though the third row lies beyond it. -/
theorem late_pole (ht : lifted M) :
    z M * (P M - c M) < c M * (P M - R M) * V M (P M) := by
  have hr := sub_pos.mpr (Ru M)
  have hz : 0 < z M := (E M).ip
  have hp : 0 < P M - R M := sub_pos.mpr (E M).rs
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith only [mul_lt_mul_of_pos_right (shifted_row M ht) hp,
    mul_pos (mul_pos hz (sub_pos.mpr (Pu M))) (sub_pos.mpr (R_c M))]

end SPR.N9.FifthGain
end
