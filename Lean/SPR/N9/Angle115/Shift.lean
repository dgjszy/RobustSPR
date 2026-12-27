import SPR.N9.Angle115.Cap

/-!
# Keep both residues when translating the head to the contact
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

theorem polar_positive {o : ℝ} (ho : o < D.r) :
    0 < D.poleShare o ∧ 0 < D.zeroShare o := by
  have hr := D.ra.trans (D.ab'.trans D.bc)
  have hp := sub_pos.mpr (ho.trans hr)
  exact ⟨div_pos (mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr D.cs)) (sub_pos.mpr D.cπ))
    (mul_pos (mul_pos hp (sub_pos.mpr (D.ab'.trans D.bc))) (sub_pos.mpr D.bc)),
    div_pos (mul_pos (mul_pos (sub_pos.mpr ho) (sub_pos.mpr ((ho.trans hr).trans D.cs)))
      (sub_pos.mpr ((ho.trans hr).trans D.cπ))) (mul_pos (mul_pos hp
        (sub_pos.mpr (ho.trans D.ra))) (sub_pos.mpr (ho.trans (D.ra.trans D.ab'))))⟩

theorem short_rescale {o t : ℝ} (ht : 0 < t) :
    D.shortFrom o t = t/(t-o)*D.short t := by
  unfold short shortFrom
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [show t * (t-o)⁻¹ * ((t-D.r)*(D.s-t)*(D.π-t) * ((D.c-t)⁻¹*t⁻¹)) =
    (t*t⁻¹)*((t-D.r)*(D.s-t)*(D.π-t) * ((D.c-t)⁻¹*(t-o)⁻¹)) by ring,
    mul_inv_cancel₀ ht.ne',one_mul]

namespace Live
variable {D} (h : D.Live)
include h

theorem polar_cap {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    D.zeroShare o + D.poleShare o < 1 := by
  have hab := D.ab'
  have hb := D.athe.trans hab
  have ha := ho.trans D.ra
  have he : D.b/(D.b-o) ≤ D.a/(D.a-o) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (ha.trans hab)) (sub_pos.mpr ha)]
    linarith only [mul_nonneg hp (sub_pos.mpr hab).le]
  have h₁ : 0 < D.short D.b :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr (D.ra.trans hab))
      (sub_pos.mpr (D.bc.trans D.cs))) (sub_pos.mpr (D.bc.trans D.cπ)))
      (mul_pos hb (sub_pos.mpr D.bc))
  have hu : D.shortFrom o D.b < D.shortFrom o D.a := by
    rw [D.short_rescale hb,D.short_rescale D.athe]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right he h₁.le)
      (mul_lt_mul_of_pos_left h.short_strict (div_pos D.athe (sub_pos.mpr ha)))
  have hs := sub_pos.mpr hu
  rw [D.cap_eq ha] at hs
  linarith only [pos_of_mul_pos_right hs (sub_pos.mpr hab).le]
end Live

end
end SPR.N9.Twelve.Frame
