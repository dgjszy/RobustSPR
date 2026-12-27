import SPR.N8.Horizontal.Tangent

/-!
# A uniform budget including the small-width face
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem debit_price : F.f * F.toFrame.debit ≤ F.z ^ 2 * F.height := by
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
  rw [Frame.debit,F.sw,← F.center,height]
  calc
    _ = F.z^2*((F.w^2/F.f+F.w^2/F.h)+F.w^2/(F.f*F.h)*(F.k*(1+F.a*F.η))) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_of_le_one_left
      (by positivity) hb)) (sq_nonneg _)

theorem credit : F.f * (F.G / F.mass * F.toFrame.tangent F.N) ≤ F.z ^ 2 * F.height := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ F.fp.le) F.debit_price
  have := zero_lt_one.trans F.rich
  rw [div_mul_eq_mul_div,div_le_iff₀ this,mul_comm _ F.mass]
  exact F.early

/-- The scalar test G. -/
theorem payment : F.m * F.slope < F.z ^ 2 * F.height :=
  F.slope_bound.trans_le F.credit

theorem small : F.a * F.k ≤ F.η * F.w ^ 2 * (F.w ^ 2 * F.τ * F.height / F.k ^ 2) := by
  have h_0 := F.wp
  have h_1 := F.ep
  have h_2 := F.kp
  have h_3 := F.tp
  have h : F.m*(F.k*F.τ*F.η) < F.z^2*F.height := by
    apply lt_of_le_of_lt _ F.payment
    apply mul_le_mul_of_nonneg_left _ F.mp.le
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left F.ap.le) (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr F.et.le) F.mp.le))
  unfold m z at h
  field_simp at h ⊢
  exact h.le

end Scale

end
end SPR.N8.Horizontal
