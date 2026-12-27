import SPR.N9.Pivot.Discount
import SPR.N8.Central.Bilinear

/-!
# A three-secant obstruction without splitting the quintic
-/

namespace SPR.N9.Pivot

noncomputable section


open SPR.N8.Central

structure Estimate (A : Layout) (g : ℝ → ℝ) : Prop where
  lower : value A < A.d * g A.d
  cap : ∀ {i j}, 0 < i → i < j → j ≤ A.d →
    g j - g i ≤ (j-i) * (1-bill A/(i*j))
  rise : g A.a * ((A.u-A.a)*(A.d-A.a)) < g A.b * ((A.u-A.b)*(A.d-A.b))

namespace Estimate

variable {A : Layout} {g : ℝ → ℝ} (h : Estimate A g)
include h

theorem slope {t : ℝ} (ht : A.s ≤ t) (hd : t ≤ A.d) :
    g t - g A.e ≤ (t - A.e) * (1 - A.p * A.s / (A.u * t)) := by
  have hp := A.sp.trans_le ht
  refine (h.cap A.ep ((es A).trans_le ht) hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr ((es A).trans_le ht)).le
  apply sub_le_sub_left
  refine le_trans ?_ (div_le_div_of_nonneg_right (base_le A) (mul_pos A.ep hp).le)
  have he := A.ep
  have hu := A.up
  unfold base
  field_simp
  exact le_rfl

theorem rise_e :
    (A.d - A.e) * ((A.u - A.s) / (A.d - A.u)) * (1 - A.p / A.u) < g A.e := by
  have hd := A.dp
  have hu := A.up
  have h₁ := sub_pos.mpr A.ud
  have ht := h.slope A.sd.le le_rfl
  have he := (wall_value A).trans_lt h.lower
  unfold wall at he
  rw [mul_div_assoc] at he
  field_simp at ht he ⊢
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [mul_le_mul_of_nonneg_right ht h₁.le,mul_lt_mul_of_pos_right he hu]

theorem two_values :
    g A.s * ((A.u-A.s)*(A.d-A.e)) < g A.e * ((A.u-A.e)*(A.d-A.s)) := by
  have ht := h.slope le_rfl A.sd.le
  rw [mul_div_mul_right _ _ A.sp.ne'] at ht
  have he := h.rise_e
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr A.ud)] at he
  generalize 1 - A.p / A.u = k at he ht
  linarith only [mul_le_mul_of_nonneg_right ht
    (mul_pos (sub_pos.mpr A.su) (sub_pos.mpr A.ed)).le,
    mul_lt_mul_of_pos_left he (sub_pos.mpr (es A))]

theorem upper_b :
    g A.b < A.lam * (1 - bill A / (A.a * A.b)) := by
  have hab := sub_pos.mpr A.ab
  have ha := sub_pos.mpr A.au
  have hd := sub_pos.mpr (A.au.trans A.ud)
  have h₁ := h.cap A.ap A.ab A.bd.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos ha hd).le
  rw [Layout.lam,div_mul_eq_mul_div,lt_div_iff₀ A.den_pos]
  apply lt_of_mul_lt_mul_left _ hab.le
  unfold Layout.denom
  generalize 1-bill A/(A.a*A.b) = q at h₂ ⊢
  linarith only [h.rise,h₂]

theorem upper : A.d * g A.d + A.rate * bill A < A.budget := by
  have h₁ := h.cap A.bp A.bd le_rfl
  have h₂ := h.upper_b
  have ha := A.ap
  have hb := A.bp
  have hd := A.dp
  unfold Layout.rate Layout.budget
  field_simp at h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_lt_mul_of_pos_left h₂ hd]

theorem impossible (hodd : A.a - A.e ≤ A.s - A.b →
    g A.e * ((A.u - A.e) * (A.d - A.s)) ≤ g A.s * ((A.u - A.s) * (A.d - A.e))) : False := by
  have hh : A.s - A.b < A.a - A.e := lt_of_not_ge (fun he ↦ h.two_values.not_ge (hodd he))
  exact h.upper.not_ge ((A.lower hh.le).trans (add_le_add h.lower.le le_rfl))

end Estimate

end
end SPR.N9.Pivot

