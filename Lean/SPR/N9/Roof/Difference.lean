import SPR.N9.Roof.Jet

/-!
# The contribution of the inner conjugate factors
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

omit p in
theorem residual :
    1/F.B + F.s/(F.u*F.k) + F.s/(F.v*F.k) - 1/C.g ≤ F.s*C.diff := by
  have h_0 := F.sp
  have h_1 := F.AP
  have h_2 := F.bp
  have h_3 := F.fp
  have h_4 := F.hp
  have he := C.ep
  have hg := C.pos
  have ha : C.m/(C.e^2*F.s) ≤ 1/(F.s*F.A) := by
    field_simp
    linarith only [C.inv]
  have hb : F.s*(C.n/(C.g^2*F.s)) ≤ 1/C.g := by
    field_simp
    exact C.ng
  have hi : F.s*(1/(F.s*F.B)) = 1/F.B := by field_simp
  unfold Images.diff
  have hf := mul_pos F.sp (one_div_pos.mpr F.fp)
  have hh := mul_pos F.sp (one_div_pos.mpr F.hp)
  have ha' := mul_le_mul_of_nonneg_left ha F.sp.le
  simp only [div_eq_mul_inv] at hb hi hf hh ha' ⊢
  linarith only [hi,hb,hf,hh,ha']

omit p in
theorem refund :
    1/(C.g * P.e) ≤ F.s / (C.N * P.e) := by
  have := C.ep
  have := C.pos
  have := F.sp
  have := P.ep
  unfold Images.N Images.major Residual.N
  dsimp only
  field_simp
  exact C.et

omit p in
theorem correction : 1/(2*P.G) - 1/(2*P.T) = (P.e^2-1)/(2*P.T) := by
  have := P.gp
  have := P.tp
  field_simp
  linarith only [P.sqe]
end View
end
end SPR.N9.Roof

