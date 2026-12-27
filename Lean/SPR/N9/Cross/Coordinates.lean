import SPR.N9.Cross.Rescale

/-!
# Both charges evaluated in a single scale
-/

namespace SPR.N9.Cross

noncomputable section

namespace Domain

variable (C : Domain)

theorem sy : (1 + C.y) * C.s = C.n := by linarith only [C.ys]

theorem point (z A : ℝ) (he : A * (C.n * (C.n + 1)) = (C.n + z) * (C.n - C.s)) :
    (1 + C.y) * (C.d + (1 + C.x) + C.L * (A - 1)) = z * C.y * C.d := by
  rw [C.ld,C.sd]
  apply mul_left_cancel₀ C.sp.ne'
  rw [← mul_assoc,mul_comm C.s (1 + C.y),C.sy,
    ← mul_assoc C.s (z * C.y),← mul_assoc C.s z C.y,mul_right_comm C.s z C.y,mul_comm C.s C.y,C.ys]
  linarith only [congrArg (fun w ↦ w * C.d) he]

theorem ad : (1 + C.y) * (C.d + (1 + C.x) + C.L * C.u) = C.a * C.y * C.d := by
  simpa [U] using C.point C.a C.U C.ua

theorem bd : C.a * C.y * C.d + (1 + C.y) * C.L * C.v = C.b * C.y * C.d := by
  have hb := C.point C.b C.V C.vb
  unfold V U at hb
  linarith only [C.ad,hb]

theorem Bd : C.y * (C.d + (1 + C.y)) + C.w * (C.b * C.y * C.d) = C.B * C.y * C.d := by
  rw [C.td,w,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ C.b₀.ne']
  ring

theorem gd : C.L * C.U = ((1 + C.a / C.n) * C.s) * C.y * C.d := by
  rw [C.ld]
  have hn := C.np
  field_simp
  rw [mul_assoc _ C.s C.y,mul_comm C.s C.y,C.ys]
  linarith only [congrArg (fun w ↦ w * C.d) C.ua]

theorem hd : C.y * (1 + C.x) * C.u = (C.p - C.s) * C.d * C.U := by
  rw [C.sd,← mul_assoc,C.ys]
  have h := C.uc
  unfold U at *
  linarith only [congrArg (fun w ↦ w * C.d) h]

/-- The comparison with H uses a single common positive denominator. -/
def den := (C.n * (1 + C.t) + (C.p - C.s) * (C.n - C.t)) * C.q + (C.p - C.s) * (C.n + C.t)

theorem denominator : C.n * C.D = C.den * C.d * C.U := by
  have h₁ : C.n * (2 + C.x) = (1 + C.x) * (C.n + C.t) := by linarith only [C.xt]
  have h₂ : C.n * C.x = (1 + C.x) * (C.n - C.t) := by linarith only [C.xt]
  unfold D den
  rw [C.td]
  linear_combination C.y * C.u * h₁ + C.y * C.u * C.q * h₂+
    (C.n + C.t + (C.n - C.t) * C.q) * C.hd

theorem payment : C.Z * C.den = C.n * (C.n + C.t) * (1 + C.t) := by
  apply mul_right_cancel₀ (mul_pos C.dp C.Up).ne'
  rw [mul_assoc,← mul_assoc C.den,← C.denominator, Z, mul_left_comm,
    div_mul_cancel₀ _ C.Dp.ne']
  ring
end Domain

end
end SPR.N9.Cross

