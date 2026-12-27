import SPR.N8.Vertical.Toll

/-!
# A uniform budget including the small-width face
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

namespace Full

variable (F : Full)

theorem debit_price : F.f * F.price ≤ F.z ^ 2 * F.bound := by
  have h_0 := F.fp
  have h_1 := F.hp
  have h_2 := F.kp
  have h_3 := F.wp
  have h_4 := F.ap
  have h_5 := F.ep
  have ha : F.w^2/F.f+F.w^2/F.h ≤ 1+F.w^2 := by
    have hb : F.w^2/F.h ≤ F.f := (div_le_iff₀ F.hp).mpr F.wf'.le
    apply (add_le_add le_rfl hb).trans
    rw [← le_sub_iff_add_le,div_le_iff₀ F.fp]
    linarith only [mul_pos (sub_pos.mpr F.ft) (sub_pos.mpr
      (F.wr.trans F.rf))]
  have hb : F.w^2/(F.f*F.h) ≤ 1 := (div_le_one (by positivity)).mpr F.wf'.le
  rw [Data.price,Data.extent,F.sw,← F.center,bound]
  calc
    _ ≤ F.z^2*(2*(F.w^2/F.f+F.w^2/F.h)+F.w^2/(F.f*F.h)*(F.k*(1+F.a*F.η))) := by
      field_simp
      rw [← F.sw]
      linarith only [mul_le_mul_of_nonneg_left (F.sh.trans F.hf).le (sq_nonneg F.z)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (show 2*(F.w^2/F.f+F.w^2/F.h) ≤ 2+2*F.w^2 by linarith only [ha])
      (mul_le_of_le_one_left (by positivity) hb)) (sq_nonneg _)

/-- The scalar test G. -/
theorem payment : F.m * F.toll < F.z ^ 2 * F.bound :=
  F.spent.trans_le F.debit_price

theorem small : F.a * F.k ≤ F.η * F.w ^ 2 * (F.w ^ 2 * F.τ * F.bound / F.k ^ 2) := by
  have h_0 := F.wp
  have h_1 := F.ep
  have h_2 := F.kp
  have h_3 := F.tp
  have h : F.m*(F.k*F.τ*F.η) < F.z^2*F.bound := by
    apply lt_of_le_of_lt _ F.payment
    apply mul_le_mul_of_nonneg_left _ F.mp.le
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left F.ap.le) (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr F.et.le) F.mp.le))
  unfold Scale.m Scale.z at h
  field_simp at h ⊢
  exact h.le

end Full

end
end SPR.N8.Vertical

