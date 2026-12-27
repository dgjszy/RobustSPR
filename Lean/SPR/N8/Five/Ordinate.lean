import SPR.N8.Five.Project
import SPR.N8.Five.Samples

/-!
# Five ordinate tests on the projected quartic
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Project

variable {B : Data} {I : Interp B} (P : Project I)

theorem zero : 0 < P.W 0 := by
  apply pos_of_mul_pos_right _ (B.Uearly B.upos).le
  rw [← P.one,Interp.A]
  simpa [Layout.T] using mul_pos (B.Vearly B.xpos) B.tR

theorem tau : P.W B.τ < 0 := by
  apply neg_of_mul_neg_right _ (B.Uearly B.τu).le
  rw [← P.one,Interp.A]
  simpa [Layout.R] using mul_neg_of_pos_of_neg (mul_pos B.gp I.wp)
    (mul_neg_of_neg_of_pos (sub_neg.mpr I.tb) B.tT)

theorem first : 0 < P.W B.c := by
  apply pos_of_mul_pos_right _ (B.Uearly B.cu).le
  rw [← P.one,Interp.A]
  simpa [Layout.T] using mul_pos (B.Vearly B.cx) B.cR

theorem third : 0 < P.W B.j := by
  apply pos_of_mul_pos_right _ (B.Ulate B.vj).le
  rw [← P.one,Interp.A]
  simpa [Layout.T] using mul_pos (B.Vlate B.yj) B.jR

theorem last : P.W B.l < 0 := by
  apply neg_of_mul_neg_right _ (B.Ulate B.vl).le
  apply neg_of_mul_neg_right _ (B.Vlate B.yl).le
  have he := B.finish
  rw [Layout.S] at he
  rw [← P.one,Interp.A]
  have hh := I.rise.right B.yl.le
  have hn := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.gp (B.Tlate B.jl)) hh
  linarith only [he,hn]

theorem omega : 0 < P.W I.Ω := by
  apply pos_of_mul_pos_right _ (B.Vlate I.yo).le
  rw [← P.two,Interp.A₁]
  simpa using mul_pos (B.Ulate I.vo) (B.Qpos I.yo I.ol)

end Project

end
end SPR.N8.Five
