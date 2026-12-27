import SPR.N8.Twin.Chords

/-!
# Two real anchors for a late quadratic

Subtract the comparison quadratic. The remainder is affine and its
value at the earlier anchor is nonnegative. This works even if the
anchors coincide.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

variable {x y a b g j t : ℝ} {B : Pair}

def Falls (B : Pair) (x y g j : ℝ) :=
  B.val y * ((g - x) * (j - x)) < B.val x * ((g - y) * (j - y))

private def line (B : Pair) (g j t : ℝ) := B.val t-(g-t)*(j-t)

private theorem affine (B : Pair) (g j t : ℝ) :
    line B g j t = B.val g + (2 * B.m - g - j) * (g - t) := by
  unfold line Pair.val quad
  ring

private theorem shape (h : Falls B x y g j) (hxy : x < y) :
    (2 * B.m - g - j) * (g - x) * (g - y) + B.val g * (g + j - x - y) < 0 := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hxy.le)
  unfold Falls at h
  unfold Pair.val quad at h ⊢
  linarith only [h]

theorem Falls.center (h : Falls B x y g j) (hxy : x < y) (hg : y < g)
    (hj : g ≤ j) (hp : 0 < x) : 2 * B.m < g + j := by
  have ht := shape h hxy
  have hb := B.nn (hp.trans (hxy.trans hg)).le
  have hs : 0 ≤ g+j-x-y := by linarith only [hxy,hg,hj]
  have hu := mul_nonneg hb hs
  have hk := neg_of_mul_neg_left (show (2*B.m-g-j)*(g-x)*(g-y) < 0 by linarith only [ht,hu])
    (sub_nonneg.mpr hg.le)
  linarith only [neg_of_mul_neg_left hk (sub_nonneg.mpr (hxy.trans hg).le)]

theorem Falls.at_left (h : Falls B x y g j) (hxy : x < y) (hg : y < g)
    (hj : g ≤ j) (hp : 0 < x) (ht : t ≤ x) : B.val t < (g - t) * (j - t) := by
  have h₁ : 2*B.m-g-j < 0 := by linarith only [h.center hxy hg hj hp]
  have h₂ := shape h hxy
  rw [← sub_neg]
  change line B g j t < 0
  rw [affine]
  apply neg_of_mul_neg_left _ (sub_nonneg.mpr hg.le)
  linarith only [h₂,mul_nonneg (B.nn (hp.trans (hxy.trans hg)).le)
    (sub_nonneg.mpr ((hxy.trans hg).le.trans hj)),
    mul_nonpos_of_nonpos_of_nonneg h₁.le
      (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hg.le))]

/-- Transport strict descent to every earlier chord. -/
theorem Falls.earlier (h : Falls B x y g j) (hxy : x < y) (hg : y < g)
    (hj : g ≤ j) (hp : 0 < x) (hab : a < b) (hb : b ≤ x) :
    Falls B a b g j := by
  have hn := B.nn (hp.trans (hxy.trans hg)).le
  have h₁ : 2*B.m-g-j < 0 := by linarith only [h.center hxy hg hj hp]
  let f := fun (t s : ℝ) => (2*B.m-g-j)*(g-t)*(g-s)+B.val g*(g+j-t-s)
  have step (a b c : ℝ) (ha : a ≤ b) (hc : c ≤ x) : f a c ≤ f b c := by
    have ht := sub_neg.mpr (h.at_left hxy hg hj hp hc)
    change line B g j c < 0 at ht
    rw [affine] at ht
    unfold f
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) ht.le]
  have h₃ : f a b < 0 := by
    refine lt_of_le_of_lt (step a y b (hab.trans_le (hb.trans hxy.le)).le hb) ?_
    have ht : f y b ≤ f y x := by
      have hq := shape h hxy
      have hv : (2*B.m-g-j)*(g-y)+B.val g < 0 := by
        apply neg_of_mul_neg_left _ (sub_nonneg.mpr (hxy.trans hg).le)
        linarith only [hq,mul_nonneg hn (sub_nonneg.mpr (hg.le.trans hj))]
      unfold f
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) hv.le]
    refine lt_of_le_of_lt ht ?_
    unfold f
    linarith only [shape h hxy]
  unfold Falls
  have he := mul_neg_of_pos_of_neg (sub_pos.mpr hab) h₃
  unfold f Pair.val quad at he
  unfold Pair.val quad
  linarith only [he]

end
end SPR.N8.Twin
