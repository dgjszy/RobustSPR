import SPR.N9.Roof.Ratio

/-!
# Transformation of the two complete nonic spectra
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

variable {y z : ℝ}

theorem q_form (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 9 * Q.eval (node P.c P.d F.s y z) =
      Q.eval P.d * ((y + F.s * P.G * z) * F.square y z) := by
  have hu : Form (y + F.s*z) 1 (P.U.val (node P.c P.d F.s y z))
      (P.U.val P.d) (y+F.s*P.G*z) := by
    rw [Form,pow_one]
    exact P.U.form P.dp h
  rw [P.square,P.square]
  exact hu.mul (p.toProjection.square_form h)

theorem s_form (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 9 * S.eval (node P.c P.d F.s y z) =
      Q.eval P.d * ((y + F.s * P.T * z) * C.value y z) := by
  have hu : Form (y + F.s*z) 1 (P.V.val (node P.c P.d F.s y z))
      (P.V.val P.d) (y+F.s*P.T*z) := by
    rw [Form,pow_one]
    exact P.V.form P.dp h
  rw [← P.same_d,P.ordered_factor,P.ordered_factor]
  exact hu.mul (((p.toProjection.pair_form h).mul (p.first.form h)).mul (p.second.form h))

theorem at_first (h : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * (P.p*P.f * even P.toLayout (node P.c P.d F.s y z)*
      upper P.toLayout (node P.c P.d F.s y z)) = Q.eval P.d * (weak F y z * actual F y z) := by
  have hh := (p.toProjection.weak_form h).mul (p.toProjection.actual_form h)
  rw [P.at_d,mul_assoc (P.p*P.f),mul_left_comm _ (P.p*P.f)]
  simp only [mul_assoc (P.p*P.f)]
  exact congrArg (P.p*P.f * ·) hh


omit p in
theorem center (_h : (0 : ℝ) + F.s * 1 ≠ 0) :
    node P.c P.d F.s 0 1 = P.c := by
  have := F.sp
  simp only [node,mul_zero,mul_one,zero_add]
  field_simp

theorem product :
    P.G * (F.A * F.B * F.f * F.h) ^ 2 = F.I * F.P * F.L * F.R * F.a * F.k ^ 2 * F.r := by
  have hp : (0:ℝ)+F.s*1 ≠ 0 := by simpa using F.sp.ne'
  have hh := p.at_first hp
  have hg := p.q_form hp
  rw [center (P := P) hp] at hh hg
  rw [P.at_c] at hg
  have ht : Q.eval P.d * ((0+F.s*P.G*1)*F.square 0 1) =
      Q.eval P.d * (F.s*(weak F 0 1*actual F 0 1)) := by
    rw [← hg,mul_left_comm _ F.s,← hh]
    ring
  have he := mul_left_cancel₀ P.pos_d.ne' ht
  apply mul_left_cancel₀ (pow_pos F.sp 5).ne'
  unfold Frame.square weak actual at he
  linarith only [he]

end View
end
end SPR.N9.Roof

