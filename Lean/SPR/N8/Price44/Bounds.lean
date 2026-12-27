import SPR.N8.Price44.Leaf
import SPR.N8.Price44.Inputs

/-!
# The five closed coordinate bounds
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem l1 : Lo 1 1 := by simpa using Lo.nat 1
theorem h1 : Hi 1 1 := by simpa using Hi.nat 1
theorem l2 : Lo 2 2 := by simpa using Lo.nat 2
theorem h2 : Hi 2 2 := by simpa using Hi.nat 2
theorem l3 : Lo 3 3 := by simpa using Lo.nat 3
theorem h3 : Hi 3 3 := by simpa using Hi.nat 3
theorem l4 : Lo 4 4 := by simpa using Lo.nat 4
theorem h4 : Hi 4 4 := by simpa using Hi.nat 4
theorem l9 : Lo 9 9 := by simpa using Lo.nat 9
theorem h9 : Hi 9 9 := by simpa using Hi.nat 9
theorem l27 : Lo 27 27 := by simpa using Lo.nat 27
theorem h27 : Hi 27 27 := by simpa using Hi.nat 27

def point (A : Model) : ℕ → ℝ
  | 0 => A.i
  | 1 => A.b
  | 2 => A.J
  | 3 => A.d
  | _ => A.H

structure Bounds (A : Model) (c : Cell) extends EarlyInputs A where
  inside : In (point A) c

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem il : Lo (i c) A.i := (C.inside 0).1.best ((C.inside 1).1.weaken A.bi.le)
theorem ih : Hi (I c) A.i := (C.inside 0).2
theorem bl : Lo (b c) A.b := (C.inside 1).1
theorem bh : Hi (B c) A.b := (C.inside 1).2.best ((ih C).weaken A.bp.le A.bi.le)
theorem jh : Hi (J c) A.J := (C.inside 2).2
theorem dl : Lo (d c) A.d := (C.inside 3).1
theorem dh : Hi (D c) A.d := (C.inside 3).2
theorem hl : Lo (h c) A.H := (C.inside 4).1
theorem hh : Hi (H c) A.H := (C.inside 4).2

theorem ml : Lo (m c) A.m :=
  l1.sub ((h1.sub (bl C) A.b1.le).mul (dh C)) (by have := A.mp; unfold Model.m at this; linarith)
theorem mh : Hi (M c) A.m :=
  h1.sub ((l1.sub (bh C) A.b1.le).mul (dl C)) (by have := A.mp; unfold Model.m at this; linarith)
theorem tl : Lo (t c) A.t := by
  have ht := ((bl C).mul (dl C)).div (mh C) A.mp
  rwa [← (show A.t*A.m = _ from A.te),mul_div_cancel_right₀ _ A.mp.ne'] at ht

theorem jl : Lo (j c) A.J := (C.inside 2).1.best ((tl C).weaken A.tj.le)

end Test

end
end SPR.N8.Price44
