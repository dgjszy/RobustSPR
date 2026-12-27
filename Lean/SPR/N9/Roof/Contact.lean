import SPR.N9.Roof.Transform

/-!
# One normalization, with the exact ratio of the two affine factors
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem contact : F.s * F.A * F.B * F.f * F.h = F.u * F.v * F.k ^ 2 * (C.N * P.e) := by
  have hp : (0:ℝ)+F.s*1 ≠ 0 := by simpa using F.sp.ne'
  have hg := p.s_form hp
  rw [center (P := P) hp,P.gap] at hg
  have hh := p.q_form hp
  rw [center (P := P) hp] at hh
  simp only [third,sub_self,zero_mul,mul_zero,add_zero] at hg
  have ht := mul_left_cancel₀ P.pos_d.ne' (hh.symm.trans hg)
  simp only [zero_add,mul_one] at ht
  have ha := C.value_tail.1
  have hb := F.square_tail.1
  change C.value 0 1 = _ at ha
  change F.square 0 1 = _ at hb
  rw [hb,ha,← P.sqe] at ht
  have hs := F.sp
  have hv := F.vp
  have hu := F.up
  have hk := F.kp
  have hf := F.fp
  have hn := C.np
  have he := P.ep
  have h₁ := F.AP
  have h₂ := F.bp
  have h₃ := F.hp
  have hsq : (F.s*F.A*F.B*F.f*F.h)^2 = (F.u*F.v*F.k^2*(C.N*P.e))^2 := by
    apply mul_left_cancel₀ (mul_pos (pow_pos F.sp 3) P.gp).ne'
    linarith only [ht]
  exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
    (le_of_sq_le_sq hsq.ge (by positivity))

theorem normalized : C.N * P.e < F.h := by
  have ht : F.s*F.A*F.B*F.f < F.u*F.v*F.k^2 := by
    have hu := congrArg (fun a => a * (F.s * chi P.c P.d P.v)) p.u
    rw [p.v] at hu
    have hi : F.s*F.A*F.B*F.f < (F.s * chi P.c P.d P.u) * -(F.v*F.k) := by
      rw [← p.v,← p.w,← p.a,← p.b]
      have he := P.rise
      rw [← neg_sub P.u P.c,← neg_sub P.v P.c,neg_mul_neg,
        div_lt_div_iff₀ (mul_pos (sub_pos.mpr P.cu) (sub_pos.mpr P.cv))
          (mul_pos (sub_pos.mpr P.ud) (sub_pos.mpr P.vd))] at he
      rw [chi_first P.ac P.cd,chi_first P.bc P.cd,chi,chi,chi,
        ← neg_sub P.d P.u,← neg_sub P.d P.v]
      have := sub_pos.mpr P.dw
      have := sub_pos.mpr P.vd
      have := sub_pos.mpr P.ud
      have := sub_pos.mpr (P.ac.trans P.cd)
      have := sub_pos.mpr (P.bc.trans P.cd)
      field_simp
      linarith only [mul_lt_mul_of_pos_left he (sq_pos_of_pos F.sp)]
    exact hi.trans_eq (hu.trans (by ring))
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos F.up F.vp) (sq_pos_of_pos F.kp)).le
  rw [← p.contact]
  exact mul_lt_mul_of_pos_right ht F.hp

end View
end
end SPR.N9.Roof

