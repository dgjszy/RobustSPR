import SPR.N9.FifthGain.Low

/-!
# A bound for the even gain at the second free position

The zero first root sharpens the coefficient-one inequality. The moving
gain need not decrease. Its product with the distance to K does.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face) {t : ℝ}

def V (t : ℝ) :=
  (E M).μ * (γ M - t) * (δ M - t) / ((E M).κ * (K M - t) * (N M - t))

theorem zero : V M 0 = (E M).p := by
  simp only [V,sub_zero]
  rfl

theorem total : R M + P M < z M := by
  have ht := (E M).valid.first.1
  change 0 < 1 + (E M).α / z M - R M / z M - P M / z M at ht
  have h : (E M).α = 0 := M.z0
  rw [h,zero_div,add_zero] at ht
  have hz : 0 < z M := (E M).ip
  field_simp at ht
  linarith only [ht]

theorem top_cap : V M 0 * (R M + P M) < z M := by
  have ht := (E M).valid.price
  change (E M).p * (R M / z M + P M / z M - (E M).α / z M) < 1 at ht
  have h : (E M).α = 0 := M.z0
  rw [h,zero_div,sub_zero,← add_div,← mul_div_assoc,div_lt_one (E M).ip] at ht
  rw [zero]
  exact ht

theorem kn : K M < N M := (E M).kg.trans ((E M).gd.trans (E M).dn)

theorem gain_pos (ht : t < K M) : 0 < V M t := by
  have hg := ht.trans (E M).kg
  exact div_pos (mul_pos (mul_pos (E M).μp (sub_pos.mpr hg))
    (sub_pos.mpr (hg.trans (E M).gd)))
    (mul_pos (mul_pos (E M).κp (sub_pos.mpr ht)) (sub_pos.mpr (ht.trans (kn M))))

theorem peeled (ht : t < K M) :
    V M t * (K M - t) =
      (E M).μ / (E M).κ * ((γ M - t) * ((δ M - t) / (N M - t))) := by
  have hk := sub_pos.mpr ht
  have hn := sub_pos.mpr (ht.trans (kn M))
  rw [V]
  field_simp [(E M).κp.ne']

theorem tilt (h₀ : 0 < t) (ht : t < K M) :
    V M t * (K M - t) < V M 0 * K M := by
  have hk := h₀.trans ht
  have hd := ht.trans ((E M).kg.trans (E M).gd)
  have hp := ratio_step h₀ hd (E M).dn
  have hg := ht.trans (E M).kg
  have hs := chain (show 0 < γ M - t ∧ γ M - t < γ M - 0 from
    ⟨sub_pos.mpr hg,sub_lt_sub_left h₀ _⟩) hp
  have he := peeled M hk
  rw [sub_zero (K M)] at he
  rw [peeled M ht,he]
  exact mul_lt_mul_of_pos_left hs.2 (div_pos (E M).μp (E M).κp)

theorem early_cap : V M (b M) * P M < z M := by
  have hb : 0 < b M := tp M 1 (by decide)
  have hk := (bz M).trans (E M).ik
  have hr := hb.trans (bR M)
  have hp := hr.trans (E M).rs
  have h₁ : K M * P M < (K M - b M) * (R M + P M) := by
    linarith only [mul_pos (sub_pos.mpr (bR M)) (add_pos hr hp),
      mul_pos hr (sub_pos.mpr ((total M).trans (E M).ik))]
  have h₂ := mul_lt_mul_of_pos_left h₁ (gain_pos M hk)
  have h₃ := mul_lt_mul_of_pos_right (tilt M hb hk) (add_pos hr hp)
  have h₄ := mul_lt_mul_of_pos_right (top_cap M) (hb.trans hk)
  apply lt_of_mul_lt_mul_right _ (hb.trans hk).le
  linarith only [h₂,h₃,h₄]

end SPR.N9.FifthGain
end
