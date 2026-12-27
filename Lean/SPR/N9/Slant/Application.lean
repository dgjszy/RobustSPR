import SPR.N9.Slant.Support
import SPR.N9.Slant.Local

/-!
# Applying both supports on the true spectral scale
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open SPR.N8.Slope (move_excess move_deficit major_last minor_last)

namespace Axis

variable {B : Data} (F : Axis B)

theorem firstBound (hj : 2 * B.y ≤ B.j) (hq : B.L.m ^ 2 ≤ B.L.p) :
    (1 - F.t * F.h) * (1 - F.C * F.h) * (1 - F.i * F.h + support F.t F.w F.i * F.h ^ 2) ≤
      F.R₀ (-F.h) := by
  have hc := sub_pos.mpr F.Ch
  have hy := F.atU hq
  unfold R₀
  simp only [mul_neg,← sub_eq_add_neg,neg_sq]
  rcases le_total F.t F.b with he|he
  · apply move_excess hc _
      (major_first F.tp F.wp he F.th F.g (F.disc hq) F.lower (F.wt hj))
      ((sq_nonneg _).trans hy)
    unfold b
    ring
  · rw [show F.i = F.s - F.e by unfold i e; ring]
    have ha := sub_nonneg.mpr he
    change 0 ≤ F.e at ha
    have hm := minor_first F.hp F.tp F.wp ha F.eh F.g
    rw [show 1 - (F.t + F.e) * F.h = 1 - F.t * F.h + -(F.e * F.h) by ring] at hm
    apply move_deficit F.th hc _ _ _ hm hy
    · linarith only [F.eh]
    · have hp := mul_nonneg (mul_nonneg (sub_pos.mpr F.tA).le ha) (sq_nonneg F.h)
      linarith only [hp]
    · unfold e b
      ring

theorem lastBound (hq : B.L.m ^ 2 ≤ B.L.p) :
    (F.w + F.t) * (F.w + F.C) * price F.t F.w F.i ≤
      (F.w + F.A) ^ 2 * (F.w ^ 2 + F.s * F.w + F.r) := by
  have ht := add_pos F.wp F.tp
  have hc := add_pos F.wp ((F.tp.trans F.tA).trans F.AC)
  have hy := F.atL hq
  rcases le_total F.t F.b with he|he
  · apply move_excess hc _ (major_last F.tp F.wp he F.g (F.disc hq))
      ((sq_nonneg _).trans hy)
    unfold b
    ring
  · rw [show F.i = F.s - F.e by unfold i e; ring]
    have ha : 0 ≤ F.e := sub_nonneg.mpr he
    apply move_deficit ht hc (add_pos_of_pos_of_nonneg ht ha) _ _
      (minor_last F.tp F.wp F.g F.e) hy
    · exact mul_nonneg (sub_nonneg.mpr (by linarith only [F.tA])) ha
    · unfold e b
      ring

end Axis

end
end SPR.N9.Slant


