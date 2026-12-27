import SPR.N9.Cross.Domain

/-!
# Exact changes of coordinates at both low contacts
-/

namespace SPR.N9.Cross

noncomputable section

namespace Domain

variable (C : Domain)

theorem sd : 1 + C.x = C.s * C.d := by
  have := C.sp
  have := C.tp
  unfold d x y
  field_simp
  linarith only [C.prod]

theorem td : 1 + C.y = C.t * C.d := by
  have := C.sp
  have := C.tp
  unfold d x y
  field_simp
  linarith only [C.prod]

theorem nd : (1 + C.x) * (1 + C.y) = C.n * C.d := by
  rw [C.td,← mul_assoc]
  unfold x
  rw [add_sub_cancel,div_mul_cancel₀ _ C.tp.ne']

theorem ld : C.L = (C.n + 1) * C.d := by
  suffices C.L = (1 + C.x) * (1 + C.y) + C.d by rw [this,C.nd]; ring
  unfold L d
  ring

theorem ys : C.y * C.s = C.n - C.s := by
  unfold y
  rw [sub_mul,div_mul_cancel₀ _ C.sp.ne',one_mul]

theorem xt : C.x * C.t = C.n - C.t := by
  unfold x
  rw [sub_mul,div_mul_cancel₀ _ C.tp.ne',one_mul]

theorem uc : C.U * (C.n - C.p) = C.n - C.s := by
  unfold U u
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr C.psmall).ne']
  ring

theorem ua : C.U * (C.n * (C.n + 1)) = (C.n + C.a) * (C.n - C.s) := by
  have he : C.n * (C.n + 1) = (C.n + C.a) * (C.n - C.p) := by
    unfold p f
    rw [mul_sub,mul_div_cancel₀ _ (add_pos C.np C.a₀).ne']
    ring
  rw [he,mul_left_comm,C.uc]

theorem vb : C.V * (C.n * (C.n + 1)) = (C.n + C.b) * (C.n - C.s) := by
  have hn := C.np
  unfold V v
  rw [add_mul,C.ua,div_mul_cancel₀ _ (by positivity)]
  ring

theorem vc : C.V * (C.n - C.m) = C.n - C.s := by
  apply mul_left_cancel₀ (add_pos C.np C.b₀).ne'
  rw [mul_left_comm,← C.vb]
  unfold m f
  rw [mul_sub (C.n + C.b),mul_div_cancel₀ _ (add_pos C.np C.b₀).ne']
  ring

theorem pd : 1 + C.x + (1 + C.x) * (1 + C.y) * C.u = C.p * C.d * C.U := by
  rw [C.nd,C.sd]
  have h := congrArg (fun w ↦ w * C.d) C.uc
  unfold U at *
  linarith only [h]

theorem md : 1 + C.x + (1 + C.x) * (1 + C.y) * (C.u + C.v) = C.m * C.d * C.V := by
  rw [C.nd,C.sd]
  have h := congrArg (fun w ↦ w * C.d) C.vc
  unfold V U at *
  linarith only [h]
end Domain

end
end SPR.N9.Cross

