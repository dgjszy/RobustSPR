import SPR.N9.Room115.Leading

/-!
# Two root prices with the same gain

The first two roots give a product inequality. The cubic coefficient
gives an additive inequality with the same gain on the other side.
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open Polynomial
variable (D : Axis)

theorem gain_le : D.p ≤ D.g :=
  sub_nonneg.mp (D.top_eq.symm ▸ D.width.coeff 4 : 0 ≤ D.g - D.p)

/-- Both distances are measured from actual roots. The later three roots
of the upper endpoint pay from the earlier origin. -/
theorem first_product :
    D.g * ((D.π - D.α) * (D.γ - D.α) * (D.δ - D.α)) ≤
    D.p * ((D.i - D.ρ) * (D.k - D.ρ) * (D.n - D.ρ)) := by
  have he := D.width.mono D.ap.le D.ar.le
  rw [D.actual, D.actual] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr D.ar)
  linear_combination he

theorem shift_product :
    (D.π - D.ρ) * (D.γ - D.ρ) * (D.δ - D.ρ) <
    (D.i - D.ρ) * (D.k - D.ρ) * (D.n - D.ρ) := by
  have h₁ := D.rp.trans D.pi
  have h₂ := (h₁.trans D.ik).trans D.kg
  have hu := sub_lt_sub_left D.ar D.π
  have hv := sub_lt_sub_left D.ar D.γ
  have hw := sub_lt_sub_left D.ar D.δ
  have he := mul_lt_mul hu hv.le (sub_pos.mpr h₂) ((sub_pos.mpr D.rp).trans hu).le
  have hd := mul_pos ((sub_pos.mpr D.rp).trans hu) ((sub_pos.mpr h₂).trans hv)
  apply (mul_lt_mul he hw.le (sub_pos.mpr (h₂.trans D.gd)) hd.le).trans_le
  apply le_of_mul_le_mul_left _ D.gp
  exact D.first_product.trans (mul_le_mul_of_nonneg_right D.gain_le
    (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans D.ik)))
      (sub_pos.mpr ((h₂.trans D.gd).trans D.dn))).le)

theorem shift_sum : D.π + D.γ + D.δ < D.i + D.k + D.n := by
  have h := D.late (x := 0) le_rfl
  rw [sub_zero, sub_zero] at h
  have hn := D.ap.trans ((D.ai.trans D.id').trans D.dn)
  have hh := (mul_le_mul_iff_right₀ D.gp).mp
    (h.trans (mul_le_mul_of_nonneg_right D.gain_le hn.le))
  unfold opening gap at hh
  linarith only [D.ar, hh]

end
end SPR.N9.Width115.Axis
