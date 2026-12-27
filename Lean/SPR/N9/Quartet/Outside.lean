import SPR.N9.Quartet.Signs

/-!
# The actual second and late roots control the new factors
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Bridge

variable {L : Frame} {I : Plot L} (P : Bridge I)

theorem at_early {t : ℝ} (h : L.τ < t) (ht : t < L.c) (hz : P.R t = 0) :
    t < I.β := by
  have hd := ht.trans (L.cv.trans L.vd)
  have hj := hd.trans L.dj
  have hw := (ht.trans L.cv).trans (L.vp.trans L.pw)
  have hv : 0 < L.T t := by
    rw [Frame.T,mul_assoc _ (t - L.j),mul_assoc t]
    exact mul_pos (mul_pos (L.τp.trans h) (mul_pos_of_neg_of_neg (sub_neg.mpr ht)
      (sub_neg.mpr hd))) (mul_pos_of_neg_of_neg (sub_neg.mpr hj)
        (sub_neg.mpr (hj.trans (L.jl.trans L.lz))))
  have he := P.primary t
  rw [hz,mul_zero] at he
  have hp := mul_pos (L.leftV (ht.trans (L.cv.trans L.vx)))
    (I.corepos (L.τp.trans h) h.ne' hw.ne)
  have hg : I.a t * L.T t < 0 := by linarith only [he,hp]
  exact sub_neg.mp (neg_of_mul_neg_left (neg_of_mul_neg_left hg hv.le)
    (sub_pos.mpr (hw.trans I.wW)).le)

theorem at_late {t : ℝ} (h : L.j < t) (ht : t < L.z) (hz : P.R t = 0) :
    I.Ω ≤ t ∧ t ≤ I.Z := by
  have hd := L.dj.trans h
  have hc := L.cv.trans (L.vj.trans h)
  have ha := L.vpos.trans (L.vj.trans h)
  have hv : L.T t < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos ha (sub_pos.mpr hc)) (sub_pos.mpr hd)) (sub_pos.mpr h))
    (sub_neg.mpr ht)
  have he := P.two t
  rw [hz,mul_zero,mul_zero] at he
  have hn : I.B t * L.T t ≤ 0 := by
    linarith only [he,show 0 ≤ L.Q.eval t from (L.ok.sheet false true).nonneg t ha.le]
  have hb : 0 ≤ I.b t := by
    by_contra! hs
    exact (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hs (L.late
      (L.vj.trans h))) hv).not_ge hn
  have hg : 0 < 1 + L.W.coeff 4 := Plot.ζp
  constructor
  · by_contra! hx
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg (sub_neg.mpr hx))
      (sub_pos.mpr (hx.trans I.ΩZ))).not_ge hb
  · by_contra! hx
    exact (mul_neg_of_pos_of_neg (mul_pos hg (sub_pos.mpr (I.ΩZ.trans hx)))
      (sub_neg.mpr hx)).not_ge hb

end Bridge

end
end SPR.N9.Quartet

