import SPR.N8.Horizontal.MassRatio

/-!
# Extracting a lower bound from the early reading

The dropped term is positive even near a face because the whole
interior factor A is strictly larger than m.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

def slope := (1-F.η)*F.m+F.k*F.τ*(F.a+F.η)

theorem slope_pos : 0 < F.slope :=
  add_pos (mul_pos (sub_pos.mpr F.et) F.mp)
    (mul_pos (mul_pos F.kp F.tp) (add_pos F.ap F.ep))

theorem rebate : F.A * F.B * (F.s / F.N) ≤ F.η * F.m := by
  have h_0 := F.np
  have h_1 := F.hp
  have h_2 := F.fp
  have h_3 := F.wp
  rw [← mul_div_assoc,div_le_iff₀ F.np]
  apply le_of_mul_le_mul_right _ (mul_pos F.fp F.hp)
  have ht : F.u*F.v*F.k^2 = F.η*F.m*F.w^2 := by
    rw [← F.center,m]
    field_simp
  have hb := F.contact
  rw [ht] at hb
  linarith only [hb,mul_lt_mul_of_pos_left F.wf' (mul_pos (mul_pos F.ep F.mp) F.np)]

theorem share :
    F.k * F.τ * (F.a + F.η) ≤ F.A * F.B * (F.s / (F.u * F.k) + F.s / (F.v * F.k)) := by
  have h_0 := F.kp
  have h_1 := F.up
  have h_2 := F.vp
  have h_3 := F.wp
  have h_4 := F.sp
  have h_5 := F.tp
  calc
    _ ≤ F.k*F.τ*(F.u+F.v) := mul_le_mul_of_nonneg_left F.sum (by positivity)
    _ = F.m*(F.s/(F.u*F.k)+F.s/(F.v*F.k)) := by
      rw [F.level,m]
      field_simp
      linarith only [congrArg (fun x => x*(F.u+F.v)) F.center]
    _ ≤ _ := mul_le_mul_of_nonneg_right F.mid.le (by positivity)

theorem charged {x : ℝ} (_hn : 0 ≤ x) (hx : x ≤ F.A) :
    F.m * ((1 - F.η) * x + F.k * F.τ * (F.a + F.η)) <
      F.f * (F.G / F.mass * F.toFrame.tangent F.N) := by
  have he : (1-F.η)*x+F.k*F.τ*(F.a+F.η) <
      F.A*F.B*(1/F.B+F.s/(F.u*F.k)+F.s/(F.v*F.k)-F.s/F.N) := by
    have h₁ : F.A*F.B*(1/F.B) = F.A := by
      have := F.bp
      field_simp
    linarith only [F.share,F.rebate,h₁,mul_lt_mul_of_pos_left F.ma F.ep,
      mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr F.et.le)]
  have hp := mul_pos F.AP F.bp
  refine (mul_lt_mul_of_pos_left he F.mp).trans_eq ?_
  have hm : F.m = F.f * (F.G / F.mass) * (F.A * F.B) := by
    have := zero_lt_one.trans F.rich
    field_simp
    linarith only [F.ratio]
  rw [hm,Frame.tangent]
  ring

theorem slope_bound : F.m * F.slope < F.f * (F.G / F.mass * F.toFrame.tangent F.N) := by
  exact F.charged F.mp.le F.ma.le

end Scale

end
end SPR.N8.Horizontal
