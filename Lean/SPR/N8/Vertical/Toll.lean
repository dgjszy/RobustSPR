import SPR.N8.Vertical.Gain

/-!
# Extracting a lower bound from the early reading

The dropped term is positive even near a face because the whole
interior factor A is strictly larger than m.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

namespace Full

variable (F : Full)

def toll := (1-F.η)*F.m+F.k*F.τ*(F.a+F.η)

theorem slope_pos : 0 < F.toll :=
  add_pos (mul_pos (sub_pos.mpr F.et) F.mp)
    (mul_pos (mul_pos F.kp F.tp) (add_pos F.ap F.ep))

theorem rebate : F.A * F.B * (F.s / F.C.N) ≤ F.O * F.η * F.m := by
  have h_0 := F.np
  have h_1 := F.hp
  have h_2 := F.fp
  have h_3 := F.wp
  rw [← mul_div_assoc,div_le_iff₀ F.np]
  apply le_of_mul_le_mul_right _ (mul_pos F.fp F.hp)
  have ht : F.u*F.v*F.k^2 = F.η*F.m*F.w^2 := by
    rw [← F.center,Scale.m]
    field_simp
  have hb := F.contact
  rw [ht] at hb
  have hx := mul_le_mul F.wf'.le F.hard.le F.C.ep.le (mul_pos F.fp F.hp).le
  linarith only [hb,mul_le_mul_of_nonneg_left hx (mul_pos (mul_pos F.ep F.mp) F.np).le]

theorem share :
    F.O * (F.k * F.τ * (F.a + F.η)) ≤ F.A * F.B * (F.s / (F.u * F.k) + F.s / (F.v * F.k)) := by
  have h_0 := F.kp
  have h_1 := F.up
  have h_2 := F.vp
  have h_3 := F.wp
  have h_4 := F.sp
  have h_5 := F.tp
  have h_6 := F.OP
  calc
    _ ≤ F.O*(F.k*F.τ*(F.u+F.v)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left F.sum (by positivity)) F.OP.le
    _ = F.O*F.m*(F.s/(F.u*F.k)+F.s/(F.v*F.k)) := by
      rw [F.level,Scale.m]
      field_simp
      linarith only [congrArg (fun x => x*(F.u+F.v)) F.center]
    _ ≤ _ := mul_le_mul_of_nonneg_right F.mid.le (by positivity)

theorem slope_head :
    F.O * F.m ≤ F.A + F.B - F.A * F.B * F.C.m / F.C.e ^ 2 := by
  have ha : 0 < F.A+F.B := add_pos F.AP F.bp
  have hx : F.A*F.B*F.C.m/F.C.e^2 ≤ (F.A+F.B)/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos F.C.ep)]
    have hh : F.A*F.B ≤ (F.A+F.B)/2*F.C.e := by
      linarith only [sq_nonneg (F.A-F.B),mul_le_mul_of_nonneg_left (F.me.trans F.hm) ha.le]
    linarith only [mul_le_mul_of_nonneg_right hh F.C.ep.le,
      mul_le_mul_of_nonneg_left F.hm (mul_pos F.AP F.bp).le]
  linarith only [hx,F.ba,F.mb,mul_lt_of_lt_one_left F.mp F.ot]

theorem collected : F.O * F.toll ≤ F.toData.slope := by
  unfold Data.slope toll
  linarith only [F.slope_head,F.share,F.rebate]

theorem spent : F.m * F.toll < F.f * F.price := by
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos F.OP).le
  have h₁ := mul_lt_mul_of_pos_right F.low (mul_pos F.OP F.slope_pos)
  have h₂ := mul_le_mul_of_nonneg_left F.collected (mul_pos (mul_pos F.AP F.bp) F.fp).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left F.early F.fp.le]

end Full

end
end SPR.N8.Vertical

