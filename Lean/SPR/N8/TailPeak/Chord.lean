import SPR.N8.TailPeak.Frame
import SPR.N8.ThreePairs.Comparison
import SPR.N8.Middle.Distances

/-!
# The last chord controls the product of the weak even roots
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Frame

variable (F : Frame)

open Chord

theorem lastGap (hh : F.m < F.p)
    (he : F.p / F.m < Chord.dist F.m F.p F.h * Chord.dist F.m F.p F.l) :
    F.m * F.p < F.h * F.l := by
  rw [Chord.dist,Chord.dist,abs_of_pos (sub_pos.mpr F.hm),
    abs_of_pos (sub_pos.mpr (F.hm.trans hh)),abs_of_neg (sub_neg.mpr F.ml),
    abs_of_neg (sub_neg.mpr F.pl),div_mul_div_comm,
    div_lt_div_iff₀ F.pm' (mul_pos (sub_pos.mpr F.hm)
      (neg_pos.mpr (sub_neg.mpr F.ml)))] at he
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hh).le
  linarith only [he]

theorem terminal {i j : ℝ} (hi : F.m < i) (hj : i < j) (hp : j < F.p) :
    0 < Chord.dist F.m F.p i ∧ Chord.dist F.m F.p j < Chord.dist F.m F.p i := by
  rw [Chord.dist,Chord.dist,abs_of_pos (sub_pos.mpr (hj.trans hp)),
    abs_of_pos (sub_pos.mpr hp),abs_of_neg (sub_neg.mpr hi),
    abs_of_neg (sub_neg.mpr (hi.trans hj)),neg_sub,neg_sub]
  refine ⟨div_pos (sub_pos.mpr (hj.trans hp)) (sub_pos.mpr hi),?_⟩
  rw [div_lt_div_iff₀ (sub_pos.mpr (hi.trans hj)) (sub_pos.mpr hi)]
  linarith only [mul_pos (sub_pos.mpr F.mp) (sub_pos.mpr hj)]

theorem product {a b c i j k n : ℝ} (h₁ : F.r ≤ i) (h₂ : F.s ≤ j)
    (h₃ : a ≤ F.c) (h₄ : b ≤ F.d) (h₅ : c ≤ F.j) (hi : i < j) (hj : j < F.m)
    (hk : F.m < k) (hn : k < n) (hp : n < F.p)
    (he : let f := Chord.dist F.m F.p
          f F.r * f F.s * f F.h * f F.l * (f a * f b * f c * f n) =
            F.p / F.m * (f F.c * f F.d * f F.j * (f i * f j * f k))) :
    F.m * F.p < F.h * F.l := by
  let f := Chord.dist F.m F.p
  have hm := F.dj.trans F.jm
  have hc := F.cd.trans hm
  have h : f F.r*f F.s*f a*f b*f c ≤ f i*f j*f F.c*f F.d*f F.j := by
    have e0 := Chord.left F.mp h₁ (hi.trans hj)
    have e1 := Chord.left F.mp h₂ hj
    have e2 := Chord.left F.mp h₃ hc
    have e3 := Chord.left F.mp h₄ hm
    have e4 := Chord.left F.mp h₅ F.jm
    unfold f
    gcongr <;> first | assumption | unfold Chord.dist; positivity
  obtain ⟨hk',hn'⟩ := F.terminal hk hn hp
  have ht := mul_pos (mul_pos (mul_pos (mul_pos (Middle.dist_pos (hi.trans hj) F.mp)
    (Middle.dist_pos hj F.mp)) (Middle.dist_pos hc F.mp)) (Middle.dist_pos hm F.mp))
    (Middle.dist_pos F.jm F.mp)
  have hu := (mul_le_mul_of_nonneg_right h (Chord.dist_nonneg F.m F.p n)).trans_lt
    (mul_lt_mul_of_pos_left hn' ht)
  apply F.lastGap F.mp
  by_contra! hs
  have hv := mul_le_mul_of_nonneg_left hs (mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Chord.dist_nonneg F.m F.p F.r)
      (Chord.dist_nonneg F.m F.p F.s)) (Chord.dist_nonneg F.m F.p a)) (Chord.dist_nonneg F.m F.p b))
      (Chord.dist_nonneg F.m F.p c))
      (Chord.dist_nonneg F.m F.p n))
  have hw := mul_lt_mul_of_pos_right hu (div_pos F.ppos F.pm')
  unfold f at hw
  dsimp only at he
  linarith only [hw,he,hv]

end Frame

end
end SPR.N8.TailPeak
