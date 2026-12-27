import SPR.N8.Far12.Margins

/-!
# The common price factor of the second comparison
-/

namespace SPR.N8.Head12

noncomputable section

namespace Chart.Fits

variable {R : Frame} {C : Chart} (p : C.Fits R) (H : Valid R)
include p H

theorem beq : C.B = C.N ^ 3 * C.D*
    (R.i * R.capS C.G * (1 + R.t - R.q) + R.V * (1 - R.q) * (R.capS C.G - R.q) * (1 + R.t)) := by
  rw [B, p.ieq H, p.seq H, p.teq H, p.qe, p.ve]
  ring

omit p in
theorem ratio_term :
    R.i * R.capS C.G * (1 + R.t - R.q) + R.V * (1 - R.q) * (R.capS C.G - R.q) * (1 + R.t) =
      R.V * (1 + R.t - R.q) * (R.i * R.capS C.G / R.V + (1 - R.q) * (R.capS C.G - R.q) / R.f) := by
  have hv := H.Vp
  have ht := add_pos one_pos H.tp
  have hf := H.f_den
  rw [H.f_eq]
  field_simp

theorem m_eq : 4 * C.N + 2 * C.L = C.N * ((4 + R.d) * R.M) := by
  have hd := H.dp
  rw [p.leq H, Frame.M]
  field_simp
  ring

theorem ω_eq : C.I = C.N * (R.t + R.q) * R.ω := by
  have ht := add_pos H.tp H.qp
  rw [p.ieq H, Frame.ω]
  field_simp

theorem slack_eq : C.U * C.S - C.b * C.Q * C.D = C.U * C.S * (1 - R.r / R.capS C.G) := by
  have hs := H.Sp.trans (H.capS_lt (p.gG H))
  rw [p.bq H, p.seq H]
  field_simp

omit H in
theorem bb : C.b * (C.U - C.b) = C.U ^ 2 * R.B := by
  rw [p.be, Frame.B]
  ring

theorem j_eq : C.J = C.U * C.S * (C.U * C.D * C.F) * R.Φ C.G := by
  have hx := H.Xp
  rw [J, p.slack_eq H, p.m_eq H, p.ω_eq H, mul_assoc _ C.b, p.bb, p.beq H, ratio_term (C := C) H,
    p.feq H, Frame.Φ]
  rw [div_mul_eq_mul_div (R.ω * R.M * R.B) R.X, div_mul_eq_mul_div _ R.X,
    ← mul_div_assoc _ _ R.X, eq_div_iff hx.ne']
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

end Chart.Fits

end
end SPR.N8.Head12
