import SPR.N8.Horizontal.Scale

/-!
# Factoring the two readings into one excess ratio
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem excess : F.R < F.mass := by
  have h := one_lt_div F.AP |>.mpr F.ai
  have g := one_lt_div F.bp |>.mpr F.bp'
  exact lt_mul_of_one_lt_left F.RP (one_lt_mul_of_lt_of_le F.ltL
    ((one_lt_mul_of_lt_of_le h g.le).le) |>.trans_eq (mul_comm _ _))

theorem rich : 1 < F.mass := F.ltR.trans F.excess

theorem ratio : F.G * (F.A * F.B * F.f) = F.mass * F.m := by
  have h₁ := F.AP
  have h₂ := F.bp
  have h₃ := F.wp
  unfold Frame.mass m
  field_simp
  apply mul_right_cancel₀ (sq_pos_of_pos F.hp).ne'
  have he := congrArg (fun x => F.G*(F.A*F.B)^2*F.f*F.h^2*x) F.side
  have hg := congrArg (fun x => F.h^2*x) F.product
  apply mul_right_cancel₀ F.rp.ne'
  linarith only [he,hg]

theorem ratio' : F.s * F.mass * F.h = F.G * (F.J * F.N) := by
  apply mul_right_cancel₀ F.mp.ne'
  have he := F.contact
  rw [← F.center] at he
  calc
    F.s*F.mass*F.h*F.m = F.s*(F.mass*F.m)*F.h := by ring
    _ = F.G*(F.a*F.η*F.k^2*F.N) := by
      rw [← F.ratio]
      linarith only [congrArg (F.G * ·) he]
    _ = F.G*(F.J*F.N)*F.m := by
      have := F.wp
      unfold J m
      field_simp

theorem capacity : F.s * F.mass < F.G * F.J := by
  apply lt_of_mul_lt_mul_right _ F.hp.le
  rw [F.ratio']
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_left F.nh (mul_pos F.gp F.jp)

theorem limit : F.s * F.mass < F.J :=
  F.capacity.trans_le (mul_le_of_le_one_left F.jp.le F.gt)

theorem sj : F.s < F.J := (lt_mul_of_one_lt_right F.sp F.rich).trans F.limit

theorem tt : F.τ < 1 := by
  apply lt_of_mul_lt_mul_left _ F.jp.le
  rw [mul_one]
  exact F.level.symm.trans_lt F.sj

theorem low : F.m < F.A * F.B * F.f := by
  have h := lt_mul_of_one_lt_left F.mp F.rich
  rw [← F.ratio] at h
  exact h.trans_le (mul_le_of_le_one_left (mul_pos (mul_pos F.AP F.bp) F.fp).le F.gt)

theorem mid : F.m < F.A * F.B :=
  F.low.trans (mul_lt_of_lt_one_right (mul_pos F.AP F.bp) F.ft)

theorem ma : F.m < F.A := F.mid.trans (mul_lt_of_lt_one_right F.AP F.Bt)
theorem mt : F.m < 1 := F.ma.trans F.At

end Scale

end
end SPR.N8.Horizontal
