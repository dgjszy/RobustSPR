import SPR.N8.Five.Ordinate

/-!
# The second and third roots are separated by both affine factors
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Project

variable {B : Data} {I : Interp B} (P : Project I)

theorem earlier {g : ℝ} (ht : B.τ < g) (hc : g < B.c) (he : P.W g = 0) :
    g ≤ I.β := by
  have hz := P.one g
  rw [he,mul_zero,Interp.A] at hz
  have hg := B.τp.trans ht
  have hd := hc.trans B.cd
  have ht : 0 < B.T g := mul_pos hg (mul_pos (mul_pos (sub_pos.mpr hc)
    (sub_pos.mpr hd)) (sub_pos.mpr (hd.trans B.dj)))
  have hn : 0 ≤ B.R B.L g := mul_nonneg (sq_nonneg _) (B.L.nn hg.le)
  by_contra! h
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (B.Vearly (hc.trans B.cx)).le hn)
    (mul_pos (mul_pos B.gp I.wp) (mul_pos (sub_pos.mpr h) ht))).ne' hz

theorem later {k : ℝ} (hj : B.j < k) (hl : k < B.l) (he : P.W k = 0) :
    I.Ω ≤ k := by
  have hz := P.two k
  rw [he,mul_zero,Interp.A₁] at hz
  have hn := mul_pos (B.Ulate (B.vj.trans hj)) (B.Qpos (B.yj.trans hj) hl)
  by_contra! h
  exact (add_pos hn (mul_pos (mul_pos (mul_pos B.gp I.wp) I.zp)
    (mul_pos_of_neg_of_neg (sub_neg.mpr h) (B.Tlate hj)))).ne' hz

end Project

end
end SPR.N8.Five
