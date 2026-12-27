import SPR.N9.Trident.Cap
import SPR.N9.Spaced.Large
import SPR.N9.Spaced.Estimates
import SPR.N8.Triple.Window

/-!
# Three ranges from the actual pole distances
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

open Triple (Range)

def unit (B : Data) (t : ℝ) := (t - B.v) / B.v

theorem unit_eq (t : ℝ) : unit B t * B.v = t - B.v :=
  div_mul_cancel₀ _ B.vpos.ne'

theorem monotone {t u : ℝ} (h : t < u) : unit B t < unit B u :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) B.vpos

include R

theorem branch (h : Spaced.Late B) (hm : B.L.m < 0) :
    ∃ f, Range (unit B B.y) (unit B B.j) (unit B B.p)
      ((2 * B.v - 2 * B.L.m) / B.v) I.ζ f ∧ (f = 1 → B.y ^ 2 ≤ B.L.p) := by
  have hv := B.vpos
  unfold unit
  rcases le_total B.L.p (B.y ^ 2) with hq|hq
  · obtain ⟨⟨hj,hp⟩,hs⟩ := Spaced.estimates h hq
    change 7 * B.y < 5 * B.j at hj
    change 7 * B.y < 4 * B.p at hp
    rcases le_total B.L.m (-B.y) with ht|ht
    · refine ⟨7 / 5,.mild rfl ?_ ?_ ?_,by norm_num⟩ <;> field_simp <;> linarith
    · obtain ⟨ha,hb⟩ := (show 2 * B.y < B.j ∧ 33 * B.y < 13 * B.p from hs ht)
      refine ⟨2,.sharp rfl ?_ ?_ ?_,by norm_num⟩ <;> field_simp <;> linarith [B.ypos]
  · obtain ⟨hz,_,ht,_⟩ := Spaced.largeCase R hq
    refine ⟨1,.far rfl ?_ (by linarith only [hz]) ?_,fun _ => hq⟩
    · field_simp
      by_contra! hn
      have ha := sub_pos.mpr B.vy
      nlinarith only [width I,mul_lt_mul_of_pos_right hz (sq_pos_of_pos hv),
        mul_pos (sub_pos.mpr hn) (show 0 < 7 * B.v + 10 * (B.y - B.v) by positivity)]
    · field_simp
      linarith only [ht]

end
end SPR.N9.Trident

