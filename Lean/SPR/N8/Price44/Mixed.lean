import SPR.N8.Price44.Joint

/-!
# Monotone bounds for the normalized distances
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem th : Hi (T c) A.t := by
  refine ((jh C).weaken A.tp.le A.tj.le).best ?_
  exact relative (bh C) (dh C) A.tp A.one A.b1.le A.te

theorem vl : Lo (v c) A.v := (tl C).div (jh C) A.jp
theorem vh : Hi (V c) A.v := (h1.weaken A.vv.le A.vm.le).best ((th C).div (jl C) A.jp)

theorem ll : Lo (l c) A.l :=
  l1.sub ((h1.sub (bl C) A.b1.le).mul (h1.sub (jl C) A.j1.le))
    (by have := A.lp; unfold Model.l at this; linarith)

theorem lh : Hi (L c) A.l :=
  h1.sub ((l1.sub (bh C) A.b1.le).mul (l1.sub (jh C) A.j1.le))
    (by have := A.lp; unfold Model.l at this; linarith)

theorem uh : Hi (U c) A.u :=
  h1.sub ((l1.sub (bh C) A.b1.le).mul (l1.sub (th C) A.one.le))
    (by linarith only [A.bp,mul_pos A.tp (sub_pos.mpr A.b1)])

theorem zh : Hi (Z c) A.z := by
  have hf : A.t*A.J < 1 := mul_lt_one_of_nonneg_of_lt_one_left A.tp.le A.one A.j1.le
  exact ((bh C).weaken A.zp.le A.zb.le).best (h1.sub (il C) A.i1.le |>.weaken A.zp.le
    (by linarith only [A.iz])) |>.best ((((uh C).mul (lh C)).div
      (l1.sub ((th C).mul (jh C)) hf.le) (sub_pos.mpr hf)).weaken A.zp.le C.near)

theorem roomH : Hi (room c) A.h := by
  have he := (ml C).sub ((zh C).mul (hh C)) C.offset
  exact ((h1.sub (hl C) A.H1.le).sub (he.mul ((jl C).sub (th C) A.tj.le))
    (by linarith only [C.room,A.hp])).weaken A.hp.le C.room

theorem rhoL : Lo (rho c) A.rho := (l1.weaken A.rm.le).best ((il C).div (bh C) A.bp)

end Test

end
end SPR.N8.Price44
