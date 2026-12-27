import SPR.N9.Single.Lower

/-!
# The shifted final minimum with two physical quartic widths
-/
namespace SPR.N9.Single
noncomputable section

open SPR.N8
open Polynomial Five Middle Fourth


/-- Both widths are quartics, after moving the first odd root to zero. -/
structure Contact extends Layout where
  L : Twin.Pair
  D : ℝ[X]
  E : ℝ[X]
  γ : ℝ
  δ : ℝ
  gp : 0 < γ
  dp : 0 < δ
  dw : Width D
  ew : Width E
  small : L.p * (h + j) ≤ 2 * L.m * h * j
  weak : ∀ t, 0 < t →
    0 ≤ toLayout.S L t + γ * TailPeak.core toLayout t * D.eval t + δ * toLayout.X t * E.eval t
  zero : toLayout.S L p + γ * TailPeak.core toLayout p * D.eval p + δ * toLayout.X p * E.eval p = 0

namespace Contact

variable (C : Contact)

def A (t : ℝ) := C.γ * TailPeak.core C.toLayout t * C.D.eval t
def B (t : ℝ) := C.δ * C.X t * C.E.eval t

theorem cp : C.c < C.p := C.cd.trans (C.dj.trans C.jp)
theorem rp : C.r < C.p := C.ra.trans (C.ac.trans C.cp)
theorem sp : C.s < C.p := C.su.trans (C.uv.trans (C.vd.trans (C.dj.trans C.jp)))
theorem xp : C.x < C.p := C.xy.trans C.yp
theorem hp : C.h < C.p := C.hj.trans C.jp

theorem costA : C.A C.p < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg C.gp (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr C.cp)
      (sub_neg.mpr (C.dj.trans C.jp))) (sub_neg.mpr C.jp))) (C.dw.pos _ C.ppos)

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
end SPR.N9.Single
