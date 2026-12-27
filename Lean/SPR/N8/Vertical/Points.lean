import SPR.N8.Vertical.Leaf
import SPR.N8.Vertical.Small
import SPR.N8.Vertical.BoxBounds
import SPR.N8.Horizontal.Blend

/-!
# Reading the endpoints of a valid cell
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

open Horizontal.Test

namespace Test


def coordinates (F : Full) : ℕ → ℝ
  | 0 => F.a
  | 1 => F.η
  | 2 => F.k
  | 3 => F.w
  | _ => F.τ

structure Inside (F : Full) (b : Cell) : Prop where
  mem : In (coordinates F) b
  pos : ∀ i, i < 5 → 0 < (b i).d

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h
theorem al : Lo (b 0).lo F.a := (h.mem 0).1
theorem ah : Hi (b 0).hi F.a := (h.mem 0).2
theorem el : Lo (b 1).lo F.η := (h.mem 1).1
theorem eh : Hi (b 1).hi F.η := (h.mem 1).2
theorem kl : Lo (b 2).lo F.k := (h.mem 2).1
theorem kh : Hi (b 2).hi F.k := (h.mem 2).2
theorem wl : Lo (b 3).lo F.w := (h.mem 3).1
theorem wh : Hi (b 3).hi F.w := (h.mem 3).2
theorem tl : Lo (b 4).lo F.τ := (h.mem 4).1
theorem th : Hi (b 4).hi F.τ := (h.mem 4).2

end Inside

end Test

end
end SPR.N8.Vertical

