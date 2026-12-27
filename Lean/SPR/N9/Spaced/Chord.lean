import SPR.N9.Spur.Actual
import SPR.N9.Shift.Chords
import SPR.N9.Return.Pair

/-!
# A strict product inequality at every earlier origin
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)

open Ratio

variable (B : Spur.Source true)


def edge := B.D.z false false 0
theorem ep : 0 < edge B := B.valid.zpos _ _ _
theorem ee : edge B < B.ε := B.valid.order false 0

theorem chord : step B.m B.p (edge B) < step B.m B.p B.h + step B.m B.p B.l := by
  have hm : B.j < B.m := B.left.left 7 (by decide) (by decide)
  have hj := B.left.after false false 2 (by decide) (by decide)
  have h₀ := B.left.balance B.right B.valid false true (by decide) (by decide)
  rw [B.left.even_growth B.right B.valid,B.left.odd_growth B.right B.valid,
    B.left.edge_growth B.right B.valid false false (by decide),
    B.left.edge_growth B.right B.valid true true (by decide)] at h₀
  have h₁ := step_left B.mp (B.valid.before false false 1 2 (by decide) (by decide)
    (by decide) (by decide)) (B.left.after false false 1 (by decide) (by decide))
  have h₂ := step_left B.mp (B.valid.before false false 2 4 (by decide) (by decide)
    (by decide) (by decide)) hj
  have h₃ := step_left B.mp (B.valid.after true true 0 3 (by decide) (by decide)
    (by decide) (by decide)) (B.valid.mono 3 7 (by decide) (by decide) (by decide) |>.trans hm)
  have h₄ := step_left B.mp (B.valid.after true true 1 5 (by decide) (by decide)
    (by decide) (by decide)) (B.valid.mono 5 7 (by decide) (by decide) (by decide) |>.trans hm)
  have h₅ := step_left B.mp (B.valid.after true true 2 7 (by decide) (by decide)
    (by decide) (by decide)) hm
  have h₆ := step_middle (B.left.before false false 3 (by decide) (by decide))
    (B.valid.bands false false true true 3 3 (by decide))
    (B.right.after true true 3 (by decide) (by decide))
  unfold edge Source.h Source.l Source.m Source.p
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

theorem product {s : ℝ} (hs : s < edge B) :
    (B.m - s) * (B.p - s) < (B.h - s) * (B.l - s) := by
  have ht : 0 < B.h - B.ε := B.layout.hpos
  have hh := hs.trans ((ee B).trans (sub_pos.mp ht))
  apply (Return.straddle (sub_pos.mpr hh) (sub_lt_sub_right B.hm s)
    (sub_lt_sub_right B.mp s) (sub_lt_sub_right B.pl s)).mp
  have h₁ := (step_left B.mp hs ((ee B).trans ((sub_pos.mp ht).trans B.hm))).trans (chord B)
  simpa only [step,sub_zero,sub_sub_sub_cancel_right] using h₁

end
end SPR.N9.Spaced

