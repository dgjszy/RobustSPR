import SPR.N8.Five.Layout

/-!
# Normalized data before cubic interpolation

The positive scale γ multiplies both odd endpoints. The positive scale
δ multiplies the even width, also in the reversed chart.
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

/-- The lower-even spectrum has its three specified double zeros.
The other spectrum has two prescribed double zeros. -/
structure Data extends Layout where
  L : Pair
  H : ℝ[X]
  D : ℝ[X]
  E : ℝ[X]
  γ : ℝ
  δ : ℝ
  Q₀ : ℝ → ℝ
  qform : Form 4 1 Q₀
  gp : 0 < γ
  dp : 0 < δ
  hd : H.natDegree ≤ 3
  dd : D.natDegree ≤ 3
  upper : H.coeff 3+D.coeff 3 < 0
  dw : Width D
  ew : Width E
  hτ : 0 < H.eval τ
  ha : 0 < H.eval a
  hu : H.eval u+D.eval u < 0
  hv : 0 < H.eval v+D.eval v
  hx : H.eval x < 0
  hy : 0 < H.eval y
  hp : H.eval p+D.eval p < 0
  finish : toLayout.S L l = γ*toLayout.T l*H.eval l
  odd : ∀ t, toLayout.S L t+γ*toLayout.T t*D.eval t = toLayout.U t^2*Q₀ t
  left : ∀ t, 0 < t → 0 ≤ toLayout.S L t+δ*toLayout.X t*E.eval t
  right : ∀ t, 0 < t → 0 ≤ toLayout.S L t+γ*toLayout.T t*D.eval t+δ*toLayout.X t*E.eval t
  low : ∀ t, 0 < t → 0 ≤ toLayout.S L t+γ*toLayout.T t*D.eval t
  end_at : toLayout.S L p+γ*toLayout.T p*D.eval p+δ*toLayout.X p*E.eval p = 0

namespace Data

variable (B : Data)

def q (t : ℝ) := B.S B.L t+B.γ*B.T t*B.D.eval t

theorem below {t : ℝ} (h : 0 ≤ t) : 0 ≤ B.S B.L t :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (B.L.nn h))

theorem lower_pos {t : ℝ} (hh : B.h < t) (hl : t < B.l) : 0 < B.S B.L t := by
  have ht := B.hpos.trans hh
  have he : B.X t < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (B.ra.trans (B.ac.trans (B.cs.trans
      (B.sv.trans (B.vh.trans hh)))))) (sub_neg.mpr (B.sv.trans (B.vh.trans hh))))
    (sub_neg.mpr hh)) (sub_pos.mpr hl)
  linarith only [B.left t ht,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.dp he) (B.ew.pos t ht)]

theorem sc {t : ℝ} (hr : B.r < t) (hs : t < B.s) : 0 < B.S B.L t := by
  have ht := B.rpos.trans hr
  have he : B.X t < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr hs))
    (sub_pos.mpr (hs.trans (B.sv.trans B.vh)))) (sub_pos.mpr (hs.trans (B.sv.trans B.vl)))
  linarith only [B.left t ht,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.dp he) (B.ew.pos t ht)]

theorem open_early {t : ℝ} (ha : B.a < t) (hu : t < B.u) : 0 < B.S B.L t := by
  rcases lt_or_ge t B.s with he|he
  · exact B.sc (B.ra.trans ha) he
  have ht := B.apos.trans ha
  have hd := hu.trans (B.uv.trans B.vd)
  have hn : B.T t < 0 := mul_neg_of_pos_of_neg ht
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (B.cs.trans_le he))
      (sub_pos.mpr hd)) (sub_pos.mpr (hd.trans B.dj)))
  linarith only [B.low t ht,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.gp hn) (B.dw.pos t ht)]

theorem open_late {t : ℝ} (hy : B.y < t) (hl : t < B.l) : 0 < B.q t := by
  have ht := B.ypos.trans hy
  rcases lt_or_ge B.h t with he|he
  · have hn : B.X t < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (B.ra.trans (B.ax.trans (B.xy.trans hy))))
        (sub_neg.mpr (B.sv.trans (B.vy.trans hy)))) (sub_neg.mpr he)) (sub_pos.mpr hl)
    unfold q
    linarith only [B.right t ht,
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.dp hn) (B.ew.pos t ht)]
  · have hv : B.c < t := B.cx.trans (B.xy.trans hy)
    have hn : 0 < B.T t := mul_pos ht (mul_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr hv) (sub_neg.mpr (B.dx.trans (B.xy.trans hy))))
        (sub_pos.mpr (he.trans_lt B.hj)))
    exact add_pos_of_nonneg_of_pos (B.below ht.le) (mul_pos (mul_pos B.gp hn) (B.dw.pos t ht))

end Data

end
end SPR.N8.Five
