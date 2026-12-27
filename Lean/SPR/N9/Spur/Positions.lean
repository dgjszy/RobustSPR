import SPR.N9.Spur.Samples
import SPR.N9.Spur.Project

/-!
# Two projected roots on each side of the central pair
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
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
  have hp := B.pj.trans hj
  have hc : core B.toLayout k < 0 :=
    neg_of_mul_neg_right (B.Tlate hj) hp.le
  by_contra! h
  exact (add_pos hn (mul_pos (mul_pos (mul_pos B.gp I.wp) I.zp)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (add_pos hp I.rp) (sub_neg.mpr h)) hc))).ne' hz

end Project

/-- Four simple roots located by sign tests. -/
structure Coordinates {B : Data} {I : Interp B} (P : Project I) where
  f : ℝ
  g : ℝ
  k : ℝ
  n : ℝ
  pf : 0 < f
  ft : f < B.τ
  tg : B.τ < g
  gb : g ≤ I.β
  ok : I.Ω ≤ k
  jk : B.j < k
  kl : k < B.l
  ln : B.l < n
  kn : k < n
  eq : ∀ t, P.W t = (t - f) * (t - g) * (t - k) * (t - n)

theorem Project.coords {B : Data} {I : Interp B} (P : Project I) :
    Nonempty (Coordinates P) := by
  obtain ⟨f,pf,ft,hf⟩ := P.form.down B.τp P.zero P.tau
  obtain ⟨g,tg,gc,hg⟩ := P.form.root B.τc P.tau P.first
  obtain ⟨k,jk,kl,hk⟩ := P.form.down B.jl P.third P.last
  have gk := gc.trans (B.cd.trans (B.dj.trans jk))
  have fg := ft.trans tg
  obtain ⟨Q,hq,he⟩ := Form.three (n := 1) P.form hf hg hk fg gk
  have hl := P.last
  rw [he] at hl
  have hq' := neg_of_mul_neg_right hl (mul_pos (mul_pos
    (sub_pos.mpr (fg.trans (gk.trans kl))) (sub_pos.mpr (gk.trans kl))) (sub_pos.mpr kl)).le
  rw [hq.affine] at hq'
  refine ⟨⟨f,g,k,-Q 0,pf,ft,tg,P.earlier tg gc hg,P.later jk kl hk,
    jk,kl,by linarith,by linarith,?_⟩⟩
  intro t
  rw [he,hq.affine,one_mul,sub_neg_eq_add]


end
end SPR.N9.Spur

