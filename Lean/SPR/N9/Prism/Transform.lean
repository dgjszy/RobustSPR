import SPR.N9.Prism.Model

/-!
# The same frame at both amplitudes
-/

namespace SPR.N9.Prism

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

variable {y z : ℝ}

theorem q_form (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * Q.eval (node P.c P.d F.s y z) = Q.eval P.d * F.square y z := by
  have hh := p.toProjection.square_form h
  rw [P.square,P.square,mul_left_comm _ (Q.coeff 8)]
  unfold Form at hh
  rw [hh,mul_assoc]

theorem s_form (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * S.eval (node P.c P.d F.s y z) = Q.eval P.d * C.value y z := by
  have hh := ((p.toProjection.pair_form h).mul (p.first.form h)).mul (p.second.form h)
  rw [← P.same_d,P.ordered_factor,P.ordered_factor,mul_left_comm _ (S.coeff 8),
    mul_assoc (S.coeff 8)]
  exact congrArg (S.coeff 8 * ·) hh

theorem at_first (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * (P.p*P.f * even P.toLayout (node P.c P.d F.s y z)*
      upper P.toLayout (node P.c P.d F.s y z)) = Q.eval P.d * (weak F y z * actual F y z) := by
  have hh := (p.toProjection.weak_form h).mul (p.toProjection.actual_form h)
  rw [P.at_d,mul_assoc (P.p*P.f),mul_left_comm _ (P.p*P.f)]
  simp only [mul_assoc (P.p*P.f)]
  exact congrArg (P.p*P.f * ·) hh

theorem contact : F.s * F.A * F.B * F.f * F.h = F.u * F.v * F.k ^ 2 * C.N := by
  have hp : (0:ℝ)+F.s*1 ≠ 0 := by simpa using F.sp.ne'
  have he : node P.c P.d F.s 0 1 = P.c := by
    have := F.sp
    simp only [node,mul_zero,mul_one,zero_add]
    field_simp
  have hg := p.s_form hp
  rw [he,P.gap] at hg
  have hh := p.q_form hp
  rw [he] at hh
  simp only [third,sub_self,zero_mul,mul_zero,add_zero] at hg
  have ht := mul_left_cancel₀ P.pos_d.ne' (hh.symm.trans hg)
  apply mul_left_cancel₀ F.sp.ne'
  have hl := F.sp
  have ha := F.AP
  have hb := F.bp
  have hf := F.fp
  have hu := F.up
  have hv := F.vp
  have hk := F.kp
  have hn := C.np
  apply le_antisymm
  · apply le_of_sq_le_sq _ (by positivity)
    unfold Frame.square Images.value Frame.pair quadAt at ht
    unfold Images.N Images.major Horizontal.Residual.N
    linarith only [ht]
  · have := F.hp
    apply le_of_sq_le_sq _ (by positivity)
    unfold Frame.square Images.value Frame.pair quadAt at ht
    unfold Images.N Images.major Horizontal.Residual.N
    linarith only [ht]

theorem product :
    (F.A * F.B * F.f * F.h) ^ 2 = F.I * F.P * F.L * F.R * F.a * F.k ^ 2 * F.r := by
  have hp : (0:ℝ)+F.s*1 ≠ 0 := by simpa using F.sp.ne'
  have hn : node P.c P.d F.s 0 1 = P.c := by
    have := F.sp
    simp only [node,mul_zero,mul_one,zero_add]
    field_simp
  have hh := p.at_first hp
  have hg := p.q_form hp
  rw [hn] at hh hg
  rw [P.at_c] at hg
  have ht := mul_left_cancel₀ P.pos_d.ne' (hg.symm.trans hh)
  apply mul_left_cancel₀ (pow_pos F.sp 4).ne'
  unfold Frame.square weak actual at ht
  linarith only [ht]

end View

end
end SPR.N9.Prism

