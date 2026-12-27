import SPR.N8.Vertical.Projection
import SPR.N8.Horizontal.Quadratic
import SPR.N8.Vertical.Charges

/-!
# Projective images of both residual factors
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame Image image quadAt)

structure Residual (F : Frame) where
  m : ℝ
  e : ℝ
  n : ℝ
  g : ℝ
  ep : 0 < e
  gp : 0 < g

namespace Residual
variable {F : Frame} (C : Residual F)

def N := F.s*C.g

def value (y z : ℝ) := F.pair y z*quadAt C.m C.e y (F.s*z)*quadAt C.n C.g y (F.s*z)

end Residual

/-- Both normalized quadratics use the common pole d of the actual sheets. -/
structure Mapped {S Q : ℝ[X]} (P : Sheets S Q) {F : Frame} (C : Residual F)
    : Prop extends Projection P.toLayout F where
  first : Image P.L P.c P.d C.m C.e
  second : Image P.M P.c P.d C.n C.g

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame}

namespace Sheets

variable (P : Sheets S Q)

theorem pos_d : 0 < S.eval P.d := by
  rw [P.first,line]
  exact mul_pos P.positive (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (P.ac.trans P.cd).ne) (sub_ne_zero.mpr (P.bc.trans P.cd).ne))
    (sub_ne_zero.mpr P.toLayout.dw.ne')) (sub_ne_zero.mpr P.dy.ne')))

theorem pos_c : 0 < S.eval P.c := by
  rw [P.first,line]
  exact mul_pos P.positive (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr P.ac.ne) (sub_ne_zero.mpr P.bc.ne))
    (sub_ne_zero.mpr P.cw.ne')) (sub_ne_zero.mpr P.cy.ne')))

theorem same_c : S.eval P.c = Q.eval P.c := P.same (.inl (by simp [four]))
theorem same_d : S.eval P.d = Q.eval P.d := P.same (.inl (by simp [four]))

theorem ordered_factor (t : ℝ) :
    Q.eval t = Q.coeff 8 * ((P.u - t) ^ 2 * (P.v - t) ^ 2 * P.L.val t * P.M.val t) := by
  rw [P.second]
  ac_rfl

end Sheets

theorem mapped (p : Projection P.toLayout F) : ∃ C : Residual F, Mapped P C := by
  obtain ⟨a,b⟩ := P.both P.cp (P.same_c.symm.trans_gt P.pos_c)
  obtain ⟨c,d⟩ := P.both P.dp (P.same_d.symm.trans_gt P.pos_d)
  obtain ⟨m,e,h⟩ := image P.L a c
  obtain ⟨n,g,j⟩ := image P.M b d
  exact ⟨⟨m,e,n,g,h.ep,j.ep⟩,p,h,j⟩

end
end SPR.N8.Vertical
