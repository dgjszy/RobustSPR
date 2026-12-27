import SPR.N8.Five.Project
import SPR.N9.Interval.Inner

/-!
# The five central rows with both ordinary quartics
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

/-- The new origin is the later first true root. -/
def core (B : Layout) (t : ℝ) := (B.c - t) * (B.d - t) * (B.j - t)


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
  ε : ℝ
  ep : 0 < ε
  below_zero : (-ε) * H.eval (-ε) + D.eval (-ε) < 0
  extended : ∀ t, -ε ≤ t → 0 ≤ toLayout.S L t
  upper : H.coeff 3 + D.coeff 4 < 0
  dw : Width D
  d0 : 0 < D.eval 0
  ew : Width E
  hτ : 0 < H.eval τ
  ha : 0 < H.eval a
  hu : u * H.eval u + D.eval u < 0
  hv : 0 < v * H.eval v + D.eval v
  hx : H.eval x < 0
  hy : 0 < H.eval y
  hp : p * H.eval p + D.eval p < 0
  finish : toLayout.S L l = γ * toLayout.T l * H.eval l
  odd : ∀ t, toLayout.S L t + γ * core toLayout t * D.eval t = toLayout.U t ^ 2 * Q₀ t
  left : ∀ t, 0 < t → 0 ≤ toLayout.S L t + δ * toLayout.X t * E.eval t
  right : ∀ t, 0 < t →
    0 ≤ toLayout.S L t + γ * core toLayout t * D.eval t + δ * toLayout.X t * E.eval t
  low : ∀ t, 0 < t → 0 ≤ toLayout.S L t + γ * core toLayout t * D.eval t
  end_at : toLayout.S L p + γ * core toLayout p * D.eval p + δ * toLayout.X p * E.eval p = 0

namespace Data

variable (B : Data)

def q (t : ℝ) := B.S B.L t + B.γ * core B.toLayout t * B.D.eval t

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
  have hn : core B.toLayout t < 0 := 
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (B.cs.trans_le he))
      (sub_pos.mpr hd)) (sub_pos.mpr (hd.trans B.dj))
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
    have hn : 0 < core B.toLayout t := mul_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr hv) (sub_neg.mpr (B.dx.trans (B.xy.trans hy))))
        (sub_pos.mpr (he.trans_lt B.hj))
    exact add_pos_of_nonneg_of_pos (B.below ht.le) (mul_pos (mul_pos B.gp hn) (B.dw.pos t ht))

end Data
end
end SPR.N9.Spur

