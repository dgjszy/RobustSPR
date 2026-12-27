import SPR.N8.Horizontal.MassRatio

/-!
# Bounding the early-root deficit in two ways

The second bound retains the fourth true even root. It is especially
useful near the upper end of the scale τ.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

def feeCost := F.z+(1+F.a*F.η)*(F.k/F.w)
def loss := max 0 (1-(F.A+F.B))

theorem loss_nn : 0 ≤ F.loss := le_max_left _ _
theorem loss_one : F.loss ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (add_nonneg F.AP.le F.bp.le))

theorem price_bound :
    F.toFrame.price ≤ F.A * F.B + (F.s + F.k * (1 + F.a * F.η)) / F.f := by
  have hs := F.sp
  have hu := F.up
  have hv := F.vp
  have hk := F.kp
  have hf := F.fp
  have hh := F.hp
  calc
    _ = F.A*F.B+F.s*F.A*F.B/(F.u*F.v*F.k^2)*(F.s+F.k*(F.u+F.v)) := by
      unfold Frame.price
      field_simp
      ring
    _ ≤ F.A*F.B+1/F.f*(F.s+F.k*(1+F.a*F.η)) := by
      apply add_le_add_right
      apply mul_le_mul _ (add_le_add_right (mul_le_mul_of_nonneg_left F.total hk.le) _)
        (by positivity) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hf]
      apply le_of_mul_le_mul_right _ hh
      linarith only [F.contact,mul_lt_mul_of_pos_left F.nh (show 0 < F.u*F.v*F.k^2 by positivity)]
    _ = _ := by ring

theorem bill_eq : F.w * F.feeCost = F.s + F.k * (1 + F.a * F.η) := by
  have := F.wp
  rw [feeCost, F.sw]
  field_simp

theorem bill_pos : 0 < F.feeCost := by
  have := F.wp
  have := F.zp
  have := F.kp
  have := F.ap
  have := F.ep
  unfold feeCost
  positivity

theorem discount : F.loss ≤ F.feeCost / (1 + 3 * F.z) := by
  have h := F.fee.trans_le F.price_bound
  rw [← F.bill_eq] at h
  have h₁ := F.fp
  have h₂ := F.zp
  have h₃ := F.bill_pos
  field_simp at h
  refine max_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  by_cases hc : 1 ≤ F.A+F.B
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by positivity)).trans h₃.le
  apply le_of_mul_le_mul_left _ F.wp
  rw [F.sw] at h
  linarith only [h, mul_nonneg (sub_nonneg.mpr F.wf.le) (sub_nonneg.mpr (not_le.mp hc).le),
    mul_pos (mul_pos (mul_pos F.wp F.zp) F.AP) F.bp]

theorem discount' : F.loss ≤ (1 - F.τ) * F.feeCost / (1 - F.z) := by
  have h₁ := F.fp
  have h₂ := F.bill_pos
  have h₃ := sub_pos.mpr F.tt
  have h₄ := sub_pos.mpr F.zt
  have h₅ : F.τ < 1/F.R := by
    rw [lt_div_iff₀ F.RP]
    apply lt_of_mul_lt_mul_left _ F.jp.le
    rw [← mul_assoc, mul_one,show F.J*F.τ = F.s from F.level.symm]
    exact (mul_lt_mul_of_pos_left F.excess F.sp).trans F.limit
  have ht : F.s/F.f ≤ F.τ := by
    rw [div_le_iff₀ F.fp,F.level,mul_comm F.τ]
    apply mul_le_mul_of_nonneg_right _ F.tp.le
    exact ((mul_lt_of_lt_one_left (sq_pos_of_pos F.wp) F.et).trans
      (F.wr.trans F.rf)).le
  have h := F.fee'.trans_le (mul_le_mul F.price_bound (sub_le_sub_left h₅.le 1)
    (sub_nonneg.mpr ((div_le_one F.RP).mpr F.ltR.le))
    (by rw [← F.bill_eq]; have := F.wp; have := F.AP; have := F.bp; positivity))
  rw [← F.bill_eq] at h
  have hm := mul_nonneg (mul_pos F.AP F.bp).le (sub_nonneg.mpr ht)
  field_simp at hm h
  refine max_le (by positivity) ((le_div_iff₀ h₄).mpr ?_)
  by_cases hc : 1 ≤ F.A+F.B
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) h₄.le).trans (by positivity)
  apply le_of_mul_le_mul_left _ F.wp
  rw [F.sw] at h hm
  linarith only [h,hm,mul_nonneg (sub_nonneg.mpr F.wf.le)
    (sub_nonneg.mpr (not_le.mp hc).le)]

end Scale

end
end SPR.N8.Horizontal
