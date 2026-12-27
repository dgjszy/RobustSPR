import SPR.N8.Reverse567.Distance
import SPR.N8.Envelope.Reserve

/-!
# Recover the surplus and both readings of the same odd amplitude
-/

namespace SPR.N8.Envelope

noncomputable section

open Reverse567

namespace Axis

variable {B : Frame} {w : ℝ} (P : B.Pivot w) (H : B.Data) (C : B.Coefficients)

include P

theorem oddAt {t : ℝ} (ht : w < t) :
    B.ratioH w * (t - w) / (t - w + (B.ξ - B.η)) ≤ B.oddRatio w t := by
  have hp := sub_pos.mpr ht
  have hx := B.ξπ.trans P.pπ
  have hy := B.ηξ.trans hx
  have hη := sub_pos.mpr (hy.trans ht)
  have hs := sub_pos.mpr B.ηξ
  have hr : 0 < B.ratioH w :=
    div_pos (mul_pos B.Gp (sub_pos.mpr (P.wi.trans B.iN))) (mul_pos B.gp (sub_pos.mpr (wn P)))
  rw [mul_div_assoc, Frame.oddRatio]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [div_le_div_iff₀ (add_pos hp hs) hη]
  linarith only [mul_pos hs (sub_pos.mpr hx)]

theorem x :
    (read B w).ratio / (1 + (read B w).r) ≤ (read B w).bx := by
  have ht := scale P
  have hs := sub_pos.mpr B.ηξ
  refine le_trans (le_of_eq ?_) (oddAt P (wx P))
  dsimp only [read]
  field_simp

theorem y : (read B w).ratio * (read B w).n / ((read B w).n + (read B w).r)
    ≤ (read B w).bn := by
  have ht := scale P
  have hs := sub_pos.mpr B.ηξ
  have hn := sub_pos.mpr (wn P)
  refine le_trans (le_of_eq ?_) (oddAt P (wn P))
  rw [n P]
  dsimp only [read]
  field_simp

include H

theorem gainX : B.α * (B.x - w) / (B.x * (w - B.α)) < B.χ w B.x - 1 := by
  have he := H.gainProduct P B.ix
  have hw := sub_pos.mpr P.pα
  have hx := B.xp
  have hg := B.Gp
  rw [Frame.χ]
  field_simp
  linarith only [mul_lt_mul_of_pos_right he (sub_pos.mpr (P.pα.trans (wx P)))]

theorem gain :
    (read B w).i - (read B w).B < (read B w).ε * (1 + (read B w).a) := by
  have ht := scale P
  have hw := P.pw
  have hx := B.xp
  have ha := sub_pos.mpr P.pα
  have he : (B.i - w - B.gapE) * w < B.α * (B.x - w) := by
    unfold Frame.gapE
    linarith only [H.prefix, mul_pos (sub_pos.mpr P.pπ) (sub_pos.mpr (B.ρπ.trans P.pπ)),
      mul_pos B.αp (sub_pos.mpr B.ix)]
  rw [i P]
  dsimp only [read]
  refine lt_trans ?_ (mul_lt_mul_of_pos_right (gainX P H) (by positivity))
  field_simp
  apply lt_of_mul_lt_mul_right _ hw.le
  linarith only [mul_lt_mul_of_pos_right he (mul_pos hx ha),
    sq_nonneg (B.α * (B.x - w))]

include C

theorem short : (read B w).r * (read B w).k <
    (read B w).D * ((read B w).n - (read B w).i) := by
  have ht := scale P
  have hs := sub_pos.mpr (wk P)
  have he := (lt_min_iff.mp (lt_min_iff.mp (H.reach P C)).2).1
  rw [lt_div_iff₀ hs] at he
  rw [n P, i P, ← sub_div, sub_sub_sub_cancel_right]
  dsimp only [read]
  field_simp
  exact he

theorem width : (read B w).r * ((read B w).n - (read B w).i + (read B w).k) <
    ((read B w).k - (read B w).i) * ((read B w).n - (read B w).i) := by
  have ht := scale P
  have he := (lt_min_iff.mp (lt_min_iff.mp (H.reach P C)).2).2
  rw [lt_div_iff₀ (add_pos (sub_pos.mpr B.i_n) (sub_pos.mpr (wk P)))] at he
  rw [n P, i P]
  dsimp only [read]
  simp only [← sub_div, sub_sub_sub_cancel_right]
  field_simp
  linarith only [he]

theorem price : (read B w).n + (read B w).k * (read B w).r /
    ((read B w).n - (read B w).i) < (read B w).n * (read B w).ratio := by
  have ht := scale P
  have hi := sub_pos.mpr B.i_n
  have he := (H.baseLoss P).trans_le (C.gap P)
  rw [div_lt_iff₀ hi] at he
  rw [n P, i P, ← sub_div, sub_sub_sub_cancel_right]
  dsimp only [read]
  field_simp
  linarith only [he]

theorem distance : (read B w).m < (read B w).D * ((read B w).n + (read B w).m) := by
  have ht := scale P
  have he := (max_lt_iff.mp (H.distance P C)).1
  rw [div_lt_iff₀ (add_pos (sub_pos.mpr (B.vx.trans B.xn)) ht)] at he
  rw [n P]
  dsimp only [read]
  field_simp
  linarith only [he]

end Axis

end
end SPR.N8.Envelope
