import SPR.N8.Five.Layout
import SPR.N8.Fourth.Contact
import SPR.N8.Twin.Tangent

/-!
# One contact in cell six with two cubic widths
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth


/-- Only the late upper corner has to vanish. The coefficient condition
on each cubic allows a constant or a degree drop. -/
structure Contact extends Layout where
  L : Twin.Pair
  D : ℝ[X]
  E : ℝ[X]
  γ : ℝ
  δ : ℝ
  gp : 0 < γ
  dp : 0 < δ
  odd : D.natDegree ≤ 3
  even : E.natDegree ≤ 3
  dw : Width D
  ew : Width E
  small : L.p * (h + j) ≤ 2 * L.m * h * j
  weak : ∀ t, 0 < t →
    0 ≤ toLayout.S L t + γ * toLayout.T t * D.eval t + δ * toLayout.X t * E.eval t
  zero : toLayout.S L p + γ * toLayout.T p * D.eval p + δ * toLayout.X p * E.eval p = 0

theorem slope_le {D : ℝ[X]} {t : ℝ} (hw : Width D) (hd : D.natDegree ≤ 3) (ht : 0 < t) :
    slope D t ≤ 3 / t := by
  rw [Middle.slope, div_le_div_iff₀ (hw.pos _ ht) ht]
  have hd' := D.natDegree_derivative_le
  rw [eval_eq_sum_range' (show D.derivative.natDegree < 3 by omega),
    eval_eq_sum_range' (show D.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ, coeff_derivative]
  have hp := hw.coeff
  linarith only [hp 0, mul_nonneg (hp 1) ht.le, mul_nonneg (hp 2) (sq_nonneg t)]

namespace Contact

variable (C : Contact)

def A (t : ℝ) := C.γ * C.T t * C.D.eval t
def B (t : ℝ) := C.δ * C.X t * C.E.eval t

theorem cp : C.c < C.p := C.cd.trans (C.dj.trans C.jp)
theorem rp : C.r < C.p := C.ra.trans (C.ac.trans C.cp)
theorem sp : C.s < C.p := C.su.trans (C.uv.trans (C.vd.trans (C.dj.trans C.jp)))
theorem xp : C.x < C.p := C.xy.trans C.yp
theorem hp : C.h < C.p := C.hj.trans C.jp

theorem costA : C.A C.p < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg C.gp (mul_neg_of_pos_of_neg C.ppos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr C.cp)
      (sub_neg.mpr (C.dj.trans C.jp))) (sub_neg.mpr C.jp)))) (C.dw.pos _ C.ppos)

theorem costB : C.B C.p < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg C.dp (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr C.rp) (sub_neg.mpr C.sp))
      (sub_neg.mpr C.hp)) (sub_pos.mpr C.pl))) (C.ew.pos _ C.ppos)

theorem pos : 0 < C.S C.L C.p := by
  have h : C.S C.L C.p + C.A C.p + C.B C.p = 0 := C.zero
  linarith only [h, C.costA, C.costB]

theorem residual_pos : 0 < C.L.val C.p :=
  pos_of_mul_pos_right (pos_of_mul_pos_right C.pos (sq_nonneg _)) (sq_nonneg _)

theorem mean_pos : 0 < C.L.m := by
  have h := lt_of_lt_of_le (mul_pos C.L.pp (add_pos C.hpos C.pj)) C.small
  exact pos_of_mul_pos_right (pos_of_mul_pos_left (pos_of_mul_pos_left h C.pj.le)
    C.hpos.le) (by norm_num)

theorem growth : 2 / C.p < C.L.rate C.p := by
  rw [Twin.Pair.rate, div_lt_div_iff₀ C.ppos C.residual_pos]
  have he : C.L.p < C.L.m * C.p := by
    apply lt_of_mul_lt_mul_right _ (add_pos C.hpos C.pj).le
    linarith only [C.small, mul_pos (mul_pos C.mean_pos C.hpos) (sub_pos.mpr C.jp),
      mul_pos (mul_pos C.mean_pos C.pj) (sub_pos.mpr C.hp)]
  unfold Twin.Pair.val Twin.quad
  linarith only [he]

end Contact

end
end SPR.N8.Terminal445
