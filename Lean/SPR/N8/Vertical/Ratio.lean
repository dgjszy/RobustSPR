import SPR.N8.Vertical.Scale

/-!
# Factoring the two readings into one excess ratio
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem rich : 1 < F.Λ := one_lt_mul_of_lt_of_le
  ((one_lt_div F.AP).mpr F.ai) ((one_lt_div F.bp).mpr F.bp').le

theorem ratio : F.A * F.B * F.f = (F.Λ * F.O) * F.m := by
  have h₁ := F.AP
  have h₂ := F.bp
  have h₃ := F.wp
  unfold Λ m
  field_simp
  apply mul_right_cancel₀ (sq_pos_of_pos F.hp).ne'
  have he := congrArg (fun x => (F.A*F.B)^2*F.f*F.h^2*x) F.side
  have hg := congrArg (fun x => F.h^2*x) F.product
  apply mul_right_cancel₀ F.rp.ne'
  linarith only [he,hg]

theorem ratio' : F.s * (F.Λ * F.O) * F.h = F.J * F.C.e * F.C.N := by
  apply mul_right_cancel₀ F.mp.ne'
  have he := F.contact
  rw [← F.center] at he
  calc
    F.s*(F.Λ*F.O)*F.h*F.m = F.s*((F.Λ*F.O)*F.m)*F.h := by ring
    _ = F.a*F.η*F.k^2*F.C.e*F.C.N := by rw [← F.ratio]; linarith only [he]
    _ = F.J*F.C.e*F.C.N*F.m := by
      have := F.wp
      unfold J m
      field_simp

theorem tight : F.τ * (F.Λ * F.O) * F.h = F.C.e * F.C.N := by
  apply mul_left_cancel₀ F.jp.ne'
  have hh := F.ratio'
  rw [F.level] at hh
  unfold J at *
  linarith only [hh]

theorem near_large (hn : F.C.g ≤ 1) : F.O < F.η * F.C.e := by
  have hh : F.w^2*F.C.g < F.h :=
    (mul_le_of_le_one_right (sq_nonneg F.w) hn).trans_lt
      (F.wf'.trans (mul_lt_of_lt_one_left F.hp F.ft))
  have he : F.Λ*F.O*F.h < F.η*F.C.e*F.h := by
    apply lt_of_mul_lt_mul_left _ F.sp.le
    have hb := F.ratio'
    unfold J Residual.N at hb
    linarith only [hb,mul_lt_mul_of_pos_left hh (mul_pos (mul_pos F.sp F.ep) F.C.ep)]
  exact (lt_mul_of_one_lt_left F.OP F.rich).trans
    (lt_of_mul_lt_mul_right he F.hp.le)

end Scale

end
end SPR.N8.Vertical

