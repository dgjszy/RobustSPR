import SPR.N9.Room115.Data

/-!
# Replacing the fifth late charge by the shifted true root
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Width115
variable {D : Frame} (F : D.Fifth)

theorem prem_step : D.premium D.τ < D.premium F.v := by
  rw [premium,premium,div_lt_div_iff₀ (sub_pos.mpr D.τj) (sub_pos.mpr F.vj)]
  linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr (D.jδ.trans D.δl))]

theorem shift_step : (D.n-D.τ)/(F.N-D.τ) < (D.n-F.v)/(F.N-F.v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (F.tv.trans F.vN)) (sub_pos.mpr F.vN)]
  linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr F.nN)]

theorem first_tail : D.premium D.τ*((D.n-D.τ)/(F.N-D.τ)) < F.frontTail F.v :=
  mul_lt_mul F.prem_step F.shift_step.le
    (div_pos (sub_pos.mpr D.τn) (sub_pos.mpr (F.tv.trans F.vN)))
    (div_pos (sub_pos.mpr (F.vj.trans (D.jδ.trans D.δl))) (sub_pos.mpr F.vj)).le

theorem cost_bound (b : F.Budget) :
    F.θ*(F.u+F.lost-D.τ)*(D.premium D.τ*D.back D.τ) < (D.β-D.τ)*F.frontTail F.v := by
  apply lt_trans _ (mul_lt_mul_of_pos_left F.first_tail (sub_pos.mpr D.τβ))
  have h₁ := sub_pos.mpr D.τν
  have h₂ := sub_pos.mpr (F.tv.trans F.vN)
  have h₃ := div_pos (sub_pos.mpr D.τl) (sub_pos.mpr D.τj)
  change 0 < D.premium D.τ at h₃
  have he := mul_lt_mul_of_pos_right b.top (sub_pos.mpr D.τn)
  unfold back
  field_simp
  linarith only [he]

theorem bundle_bound (b : F.Budget) :
    F.θ*(F.u+F.lost-D.τ)*D.bundle D.τ < (D.k-D.τ)*F.frontTail F.v := by
  unfold bundle risk
  rw [← mul_assoc,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr D.τβ)]
  linarith only [mul_lt_mul_of_pos_right (F.cost_bound b) (sub_pos.mpr D.τk)]

end
end SPR.N9.Twelve.Frame.Fifth
