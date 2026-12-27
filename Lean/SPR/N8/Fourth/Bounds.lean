import SPR.N8.Fourth.Leaf
import SPR.N8.Fourth.Gain

/-!
# Directed arithmetic for the physical coordinates
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem h1 : Hi 1 1 := by simpa using Hi.nat 1
theorem h2 : Hi 2 2 := by simpa using Hi.nat 2
theorem h4 : Hi 4 4 := by simpa using Hi.nat 4
theorem l1 : Lo 1 1 := by simpa using Lo.nat 1
theorem l2 : Lo 2 2 := by simpa using Lo.nat 2

variable {x y : ℝ} {a b : Fr}

theorem inc_lo (h : Lo a x) (hp : 0 < x) : Lo (inc a) (plus x) := by
  rw [show plus x = 1/(1/x+1) by unfold plus; field_simp]
  exact l1.div ((h1.div h hp).add h1) (by positivity)

theorem inc_hi (h : Hi a x) (hp : 0 < x) : Hi (inc a) (plus x) := by
  rw [show plus x = 1/(1/x+1) by unfold plus; field_simp]
  exact h1.div ((l1.div h hp).add l1) (by positivity)

theorem gap_lo (h : Lo a x) (ht : x < 1) : Lo (gap a) (debt x) :=
  h.div (h1.sub h ht.le) (sub_pos.mpr ht)

theorem gap_hi (h : Hi a x) (ht : x < 1) : Hi (gap a) (debt x) :=
  h.div (l1.sub h ht.le) (sub_pos.mpr ht)

theorem unit_lo (h : Lo a x) (k : Hi b y) (hp : 0 < x) :
    Lo (1 / (1 / a + b)) (unit x y) := by
  have := k.nn
  rw [show unit x y = 1/(1/x+y) by unfold unit; field_simp]
  exact l1.div ((h1.div h hp).add k) (by positivity)

def coordinates (F : Window) : ℕ → ℝ
  | 0 => F.t
  | 1 => F.r
  | 2 => F.y
  | _ => F.s

structure Inside (F : Window) (b : Cell) : Prop where
  tl : Lo (b 0).lo F.t
  th : Hi (b 0).hi F.t
  rl : Lo (b 1).lo F.r
  rh : Hi (b 1).hi F.r
  yl : Lo (b 2).lo F.y
  yh : Hi (b 2).hi F.y
  sl : Lo (b 3).lo F.s
  sh : Hi (b 3).hi F.s

end Test

end
end SPR.N8.Fourth
