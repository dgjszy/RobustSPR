import SPR.N9.Spur.First

/-!
# The five signs at the old origin and the weak poles
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Data

variable (B : Data)

theorem Rpos {t : ℝ} (hs : 0 < B.S B.L t) : 0 < B.R B.L t :=
  pos_of_mul_pos_right hs (sq_nonneg (B.V t))

theorem cR : 0 < B.R B.L B.c := B.Rpos (B.sc (B.ra.trans B.ac) B.cs)

theorem jR : 0 < B.R B.L B.j := B.Rpos (B.lower_pos B.hj B.jl)

theorem tR : 0 < B.R B.L 0 :=
  mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr B.τp.ne)) B.L.pos₀

theorem tT : 0 < B.T B.τ :=
  mul_pos B.τp (mul_pos (mul_pos (sub_pos.mpr B.τc)
    (sub_pos.mpr (B.τc.trans B.cd))) (sub_pos.mpr (B.τc.trans (B.cd.trans B.dj))))

theorem Tlate {t : ℝ} (ht : B.j < t) : B.T t < 0 := by
  have hd := B.dj.trans ht
  exact mul_neg_of_pos_of_neg (B.pj.trans ht) (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (B.cd.trans hd)) (sub_neg.mpr hd))
    (sub_neg.mpr ht))

theorem Qpos {t : ℝ} (hy : B.y < t) (hl : t < B.l) : 0 < B.Q₀ t := by
  apply pos_of_mul_pos_right _ (sq_nonneg (B.U t))
  rw [← B.odd]
  exact B.open_late hy hl

end Data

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
end SPR.N9.Spur

