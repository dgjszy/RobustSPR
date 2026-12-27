import SPR.N8.Middle.Path
import SPR.N8.Middle.Tangency
import SPR.N8.ThreePairs.Comparison

/-!
# From contact equations to strict and weak ratio comparisons

At 22 the even width is nondecreasing. At 44 the lower odd factor has
opposite signs at the two nodes. Eliminate the companion factor using
the two contact equalities and then apply the root pairings.
-/

namespace SPR.N8.Middle

open Polynomial SPR.General SPR.General.RadiusBound View Chord

noncomputable section

variable {K : Box 8} {W : Witness K} {d : Bool}
  {u v x y p q w r c s a h j k : ℝ} {P Q S V L : ℝ[X]}

/-- All three squared factors cancel in ratios without assuming a root
multiplicity bound or nonvanishing away from the chord endpoints. -/
theorem Quotient.ratio_eq (hl : Quotient S L x y w) (u v : ℝ) :
    ratio u v S = ratio u v L * Chord.dist u v w ^ 2 *
      Chord.dist u v y ^ 2 * Chord.dist u v x ^ 2 := by
  simp only [ratio,hl.factor,abs_mul,abs_pow,Chord.dist,div_pow,← div_mul_div_comm,
    abs_sub_comm w,abs_sub_comm y,abs_sub_comm x]

theorem early_cancel {F G : ℝ[X]} (hu : 0 < u) (hv : 0 < v) (he : Width V)
    (huv : u < v) (eu : P.eval u * F.eval u + u * Q.eval u * G.eval u = 0)
    (ev : P.eval v * F.eval v + v * Q.eval v * G.eval v = 0)
    (su : S.eval u + P.eval u * V.eval u = 0) (sv : S.eval v + P.eval v * V.eval v = 0)
    (gu : G.eval u ≠ 0) (gv : G.eval v ≠ 0) (qu : Q.eval u ≠ 0) (qv : Q.eval v ≠ 0) :
    0 < ratio u v F ∧
      v / u * (ratio u v Q * ratio u v G) ≤ ratio u v S * ratio u v F := by
  have hfu : F.eval u ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_add] at eu
    exact mul_ne_zero (mul_ne_zero hu.ne' qu) gu eu
  have hfv : F.eval v ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_add] at ev
    exact mul_ne_zero (mul_ne_zero hv.ne' qv) gv ev
  have hf : 0 < ratio u v F := div_pos (abs_pos.mpr hfv) (abs_pos.mpr hfu)
  refine ⟨hf,?_⟩
  rw [← ratio_cancel hu hv eu ev]
  apply mul_le_mul_of_nonneg_right _ hf.le
  have hr : 1 ≤ ratio u v V := by
    rw [ratio,abs_of_pos (he.pos _ hu),abs_of_pos (he.pos _ hv),one_le_div (he.pos _ hu)]
    exact he.mono hu.le huv.le
  have hs : ratio u v S = ratio u v P * ratio u v V := by
    rw [← ratio_mul,ratio,ratio,eval_mul,eval_mul,eq_neg_of_add_eq_zero_left su,
      eq_neg_of_add_eq_zero_left sv,abs_neg,abs_neg]
  rw [hs]
  exact le_mul_of_one_le_right (div_nonneg (abs_nonneg _) (abs_nonneg _)) hr

/-- Lower bound at the early chord, before division by the squared factors. -/
theorem early_ratio (b : Path W d u v x y p q w r c s a h j k) (he : Width V)
    (hd : Q.natDegree ≤ 3) (hc : Q.eval c = 0) (ha : Q.eval a = 0) (hj : Q.eval j = 0)
    (eu : P.eval u * (E K d true).eval u + u * Q.eval u * (H K d true).eval u = 0)
    (ev : P.eval v * (E K d true).eval v + v * Q.eval v * (H K d true).eval v = 0)
    (su : S.eval u + P.eval u * V.eval u = 0) (sv : S.eval v + P.eval v * V.eval v = 0)
    (gu : 0 < (H K d true).eval u) (gv : (H K d true).eval v < 0)
    (qu : Q.eval u < 0) (qv : Q.eval v < 0) :
    v / u * (Chord.dist u v x * Chord.dist u v y ^ 2) ≤ ratio u v S := by
  have hv := b.up.trans b.uv
  obtain ⟨hf,ht⟩ := early_cancel b.up hv he b.uv eu ev su sv gu.ne' gv.ne qu.ne qv.ne
  have hn : Q ≠ 0 := by intro h; simp [h] at qu
  apply le_of_mul_le_mul_right _ hf
  rw [mul_assoc (v/u)]
  exact (mul_le_mul_of_nonneg_left (b.early_product hn hd hc ha hj) (div_pos hv b.up).le).trans ht

theorem late_cancel {F G A : ℝ[X]} (hp : 0 < p) (hq : 0 < q)
    (ep : P.eval p * F.eval p + p * Q.eval p * G.eval p = 0)
    (eq : P.eval q * F.eval q + q * Q.eval q * G.eval q = 0)
    (sp : S.eval p = P.eval p * F.eval p + p * Q.eval p * A.eval p)
    (sq : S.eval q = P.eval q * F.eval q + q * Q.eval q * A.eval q)
    (gp : G.eval p < 0) (gq : 0 < G.eval q) (qp : 0 < Q.eval p) (qq : 0 < Q.eval q)
    (ap : 0 < A.eval p) (hs : 0 < S.eval q) :
    ratio p q S * ratio p q G < ratio p q P * ratio p q F * ratio p q A := by
  have h₁ := mul_pos hp qp
  have h₂ := mul_pos hq qq
  have h₃ : p * Q.eval p * A.eval p < S.eval p := by
    linarith only [sp,ep,mul_neg_of_pos_of_neg h₁ gp]
  have h₄ : S.eval q < q * Q.eval q * A.eval q := by
    linarith only [sq,eq,mul_pos h₂ gq]
  have ha := mul_pos h₁ ap
  have hb := hs.trans h₄
  have h₅ := ha.trans h₃
  have hg : 0 < ratio p q G := div_pos (abs_pos.mpr gq.ne') (abs_pos.mpr gp.ne)
  rw [ratio_cancel hp hq ep eq]
  have h₆ : ratio p q S < q/p * ratio p q Q * ratio p q A := by
    have h₇ := pos_of_mul_pos_right hb h₂.le
    rw [ratio,ratio,ratio,abs_of_pos hs,abs_of_pos h₅,abs_of_pos qp,abs_of_pos qq,
      abs_of_pos h₇,abs_of_pos ap,div_mul_div_comm,div_mul_div_comm,div_lt_div_iff₀ h₅ ha]
    exact (mul_lt_mul_of_pos_right h₄ ha).trans (mul_lt_mul_of_pos_left h₃ hb)
  convert mul_lt_mul_of_pos_right h₆ hg using 1
  ring

/-- Upper bound at the late chord. -/
theorem late_ratio (b : Path W d u v x y p q w r c s a h j k) (hf : Four P r s h k)
    (ep : P.eval p * (E K d false).eval p + p * Q.eval p * (H K d false).eval p = 0)
    (eq : P.eval q * (E K d false).eval q + q * Q.eval q * (H K d false).eval q = 0)
    (sp : S.eval p = P.eval p * (E K d false).eval p + p * Q.eval p * (H K d true).eval p)
    (sq : S.eval q = P.eval q * (E K d false).eval q + q * Q.eval q * (H K d true).eval q)
    (gp : (H K d false).eval p < 0) (gq : 0 < (H K d false).eval q)
    (qp : 0 < Q.eval p) (qq : 0 < Q.eval q) (ap : 0 < (H K d true).eval p)
    (hs : 0 < S.eval q) :
    ratio p q S < Chord.dist p q r * Chord.dist p q s * Chord.dist p q (W.band d 1 true) *
      Chord.dist p q y ^ 2 * Chord.dist p q w ^ 2 := by
  have hp := b.up.trans (b.uv.trans (b.vx.trans (b.xy.trans b.yp)))
  have hq := hp.trans b.pq
  have hn : P ≠ 0 := by
    intro hz
    simp only [hz,eval_zero,zero_mul,zero_add] at eq
    exact (mul_pos (mul_pos hq qq) gq).ne' eq
  apply lt_of_mul_lt_mul_right _ (div_pos (abs_pos.mpr gq.ne') (abs_pos.mpr gp.ne)).le
  exact (late_cancel hp hq ep eq sp sq gp gq qp qq ap hs).trans_le
    (b.late_product hn hf.degree hf.first hf.second hf.third hf.fourth)

end
end SPR.N8.Middle
