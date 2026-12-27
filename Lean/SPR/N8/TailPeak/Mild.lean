import SPR.N8.TailPeak.Slow
import SPR.N8.TailPeak.Impossible
import SPR.N8.TailPeak.FinalBound

/-!
# Tail distances when the constant term is at most y squared
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test Test.Mode

theorem mild (h : P.L.p ≤ P.y ^ 2) (hl : P.j * P.t < P.h * P.l) :
    7 * P.y < 5 * P.j ∧ 7 * P.y < 4 * P.p := by
  have he : P.A < 7/3 := by
    by_contra! hn
    have H := P.slowCase h (by linarith)
    apply H.impossible _ _ hl
    · norm_num [interval,Certificate.Span.Has]
      constructor <;> linarith only [hn,H.eight]
    · norm_num [eMax,show slow ≠ narrow by decide,N]
      linarith only [H.small]
  have hp : 7*P.y < 4*P.t := by
    rw [A,div_lt_iff₀ (sub_pos.mpr P.yt)] at he
    linarith only [he]
  refine ⟨?_,by linarith only [hp,P.tp]⟩
  by_contra! hh
  have hu : P.G*(840-2*(120*P.A)) ≤ 5*(120*P.A) := by
    have := sub_pos.mpr P.jt
    have := sub_pos.mpr P.yt
    have := P.pos
    unfold G A
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right hh P.pos.le]
  have ha : 7/4 ≤ P.A := by
    by_contra! hs
    have hg : 2*P.A-1 < P.G := by linarith only [P.sg,P.lowerSlope,P.slowSlope h]
    linarith only [hu,mul_lt_mul_of_pos_right hg (show 0 < 840-2*(120*P.A) by linarith),
      mul_pos (sub_pos.mpr P.Ap) (sub_pos.mpr hs)]
  have H := P.slowCase h ha
  apply H.exclude _ _ _ _ hl
  · unfold Range; constructor <;> linarith only [ha,he]
  · norm_num [baseE,N,show slow ≠ narrow by decide]; linarith only [P.ep]
  · norm_num [baseG,N,show slow ≠ narrow by decide]
    have := H.sg.trans_le P.sg
    norm_num [g,f] at this
    linarith only [ha,this]
  · simpa [bot,top,N] using hu

end Point

end
end SPR.N8.TailPeak
