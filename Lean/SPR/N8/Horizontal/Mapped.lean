import SPR.N8.Horizontal.Earlier
import SPR.N8.Horizontal.Later
import SPR.N8.Horizontal.Form

/-!
# Choosing the two quadratic images for the same spectrum
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


open Infinity

/-- Both normalized quadratics use the original common pole d. -/
structure Mapped {S Q : ℝ[X]} (P : Data S Q) {F : Frame} (C : Residual F)
    : Prop extends Projection P.toLayout F where
  first : Image P.L P.c P.d C.m C.e
  second : Image P.M P.c P.d C.n C.g

variable {S Q : ℝ[X]} {P : Data S Q} {F : Frame}

theorem mapped (p : Projection P.toLayout F) : ∃ C : Residual F, Mapped P C := by
  obtain ⟨m,e,h⟩ := image P.L (Image.early_pos P.ap P.early P.ac)
    (Image.early_pos P.ap P.early (P.ac.trans P.cd))
  obtain ⟨n,g,j⟩ := image P.M (Image.late_pos P.cp (P.cy.trans P.late))
    (Image.late_pos (P.cp.trans P.cd) (P.dy.trans P.late))
  obtain ⟨ha,hb,hc,hd⟩ := h.earlier P.ap P.early P.ac P.cd
  obtain ⟨ht,hu,hv⟩ := j.later P.cp P.cd P.dy P.late
  rw [p.a] at ha hd
  have hw := mul_lt_mul_of_pos_left hv F.sp
  rw [p.y] at hw
  exact ⟨⟨m,e,n,g,h.ep,j.ep,ha,hb,hc,hd,ht,hu,hw⟩,p,h,j⟩

namespace Data

variable (P : Data S Q)

theorem dp : 0 < P.d := P.cp.trans P.cd

theorem pos_d : 0 < Q.eval P.d := by
  rw [P.square,sq]
  exact mul_pos P.positive (mul_pos (mul_pos (mul_pos
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (P.ac.trans P.cd).ne))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (P.bc.trans P.cd).ne)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr P.toLayout.dw.ne')))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr P.dy.ne')))

theorem same_d : S.eval P.d = Q.eval P.d := by rw [P.gap]; simp [third]

theorem ordered_factor (t : ℝ) :
    S.eval t = S.coeff 8 * ((P.u - t) ^ 2 * (P.v - t) ^ 2 * P.L.val t * P.M.val t) := by
  rw [P.second]
  ac_rfl

end Data

end
end SPR.N8.Horizontal
