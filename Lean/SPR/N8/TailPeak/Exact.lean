import SPR.N8.TailPeak.SharpCase
import SPR.N8.TailPeak.Impossible
import SPR.N8.TailPeak.FinalBound

/-!
# Strict distance bounds without a discriminant assumption
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test Test.Mode

theorem strong (h : P.L.p ≤ P.y ^ 2) (hm : -P.y ≤ P.L.m)
    (hl : P.j * P.t < P.h * P.l) :
    2 * P.y < P.j ∧ 33 * P.y < 13 * P.p := by
  have H := P.sharpCase wide (by decide) h hm hl
  have H' := P.sharpCase narrow (by decide) h hm hl
  have he : P.A < 33/20 := by
    by_contra! hn
    apply H.impossible _ _ hl
    · norm_num [interval,Certificate.Span.Has]
      constructor <;> linarith only [hn,H.eight]
    · norm_num [eMax,N,show wide ≠ narrow by decide]
      linarith only [H.small]
  have hp : 33*P.y < 13*P.t := by
    rw [A,div_lt_iff₀ (sub_pos.mpr P.yt)] at he
    linarith only [he]
  refine ⟨?_,by linarith only [hp,P.tp]⟩
  by_contra! hh
  have hu : P.G*(2-P.A) ≤ P.A := by
    have := sub_pos.mpr P.jt
    have := sub_pos.mpr P.yt
    have := P.pos
    unfold G A
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right hh P.pos.le]
  have ha : 29/20 ≤ P.A := by
    by_contra! ht
    exact (slowest P.Ap ht.le).not_gt
      ((mul_lt_mul_of_pos_right H.sixth (show 0 < 2-P.A by linarith)).trans_le hu)
  rcases lt_or_ge P.A (31/20) with ht|ht
  · apply H.exclude _ _ _ _ hl
    · unfold Range; constructor <;> linarith only [ha,ht]
    · norm_num [baseE,N,show wide ≠ narrow by decide]; linarith only [P.ep]
    · norm_num [baseG,N,show wide ≠ narrow by decide]
      linarith only [H.sixth,Test.middle ha]
    · norm_num [bot,top,N,show wide ≠ slow by decide]; linarith only [hu]
  · apply H'.exclude _ _ _ _ hl
    · unfold Range; constructor <;> linarith only [ht,he]
    · by_contra! hn
      apply H'.impossible _ (by simpa [baseE,eMax] using hn) hl
      norm_num [interval,Certificate.Span.Has]
      constructor <;> linarith only [ht,he]
    · norm_num [baseG,N]
      linarith only [H'.sixth,Test.upper ht]
    · norm_num [bot,top,N,show narrow ≠ slow by decide]; linarith only [hu]

end Point

end
end SPR.N8.TailPeak
