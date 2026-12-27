import SPR.N8.Vertical.Form
import SPR.N8.Vertical.Mapped

/-!
# All four measurements in a common projective coordinate
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

variable {y z : ℝ}

theorem square_form (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * S.eval (node P.c P.d F.s y z) = S.eval P.d * F.square y z := by
  have hh := p.toProjection.square_form h
  rw [P.first,P.first,mul_left_comm _ (S.coeff 8)]
  unfold Form at hh
  rw [hh,mul_assoc]

theorem residual_form (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * Q.eval (node P.c P.d F.s y z) = S.eval P.d * C.value y z := by
  have hh := ((p.toProjection.pair_form h).mul (p.first.form h)).mul (p.second.form h)
  rw [P.same_d,P.ordered_factor,P.ordered_factor,mul_left_comm _ (Q.coeff 8),
    mul_assoc (Q.coeff 8)]
  exact congrArg (Q.coeff 8 * ·) hh

theorem at_first (h : y + F.s * z ≠ 0) :
    let t := node P.c P.d F.s y z
    (y + F.s * z) ^ 8 * (t * (P.m₀ * third P.toLayout t) * (P.q * upper P.toLayout t)) =
      S.eval P.d * (weak F y z * actual F y z) := by
  have hh := (p.toProjection.weak_form h).mul (p.toProjection.actual_form h)
  rw [P.at_d]
  dsimp only
  unfold Form at hh
  linear_combination (P.m₀*P.q)*hh

theorem contact : F.s * F.A * F.B * F.f * F.h = F.u * F.v * F.k ^ 2 * C.e * C.N := by
  have hp : (0:ℝ)+F.s*1 ≠ 0 := by simpa using F.sp.ne'
  have he : node P.c P.d F.s 0 1 = P.c := by
    have := F.sp
    simp only [node,mul_zero,mul_one,zero_add]
    field_simp
  have hg := p.residual_form hp
  have hh := p.square_form hp
  rw [he] at hg
  rw [he,P.same_c] at hh
  have ht := mul_left_cancel₀ P.pos_d.ne' (hh.symm.trans hg)
  apply mul_left_cancel₀ F.sp.ne'
  have := F.sp
  have := F.AP
  have := F.bp
  have := F.fp
  have := F.hp
  have := F.up
  have := F.vp
  have := F.kp
  have := C.ep
  have := C.gp
  unfold Residual.N
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  unfold Frame.square Residual.value Frame.pair quadAt at ht
  linarith only [ht]

theorem product :
    (F.A * F.B * F.f * F.h) ^ 2 = F.I * F.P * F.O * F.a * F.k ^ 2 * F.r := by
  have hp : (0:ℝ)+F.s*1 ≠ 0 := by simpa using F.sp.ne'
  have hn : node P.c P.d F.s 0 1 = P.c := by
    have := F.sp
    simp only [node,mul_zero,mul_one,zero_add]
    field_simp
  have hh := p.at_first hp
  dsimp only at hh
  have hg := p.square_form hp
  rw [hn] at hh hg
  rw [P.at_c] at hg
  have ht := mul_left_cancel₀ P.pos_d.ne' (hg.symm.trans hh)
  apply mul_left_cancel₀ (pow_pos F.sp 4).ne'
  unfold Frame.square weak actual at ht
  linarith only [ht]

end Mapped

end
end SPR.N8.Vertical
