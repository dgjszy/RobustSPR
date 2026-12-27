import SPR.N9.ShortGap.Interior

/-!
# Two independent upper bounds on the third true root and the width test
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Stack SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh)
open SPR.N8.Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 val Exact exact_val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem highPart : Hi (part b) (F.G - F.q) :=
  roundUp (((h.highR.mul (h1.sub h.sl F.st.le)).div
    (l1.sub (h.highY.mul h.highG) (Screen.dt (F := F)).le)
    (sub_pos.mpr (Screen.dt (F := F)))).weaken (sub_pos.mpr h.hf.edge).le h.hf.outer)

theorem highLimit : Hi (ShortGap.limit b) F.G := by
  have hp := h.highR.add ((h.highY.mul h.highG).mul h.highPart)
  apply hp.weaken (F.qp.trans h.hf.edge).le
  have he := (le_div_iff₀ (sub_pos.mpr (Screen.dt (F := F)))).mp h.hf.outer
  rw [Scale.δ] at he
  rw [Scale.q] at he ⊢
  linarith only [he]


variable {j : ℕ} (hc : charge b j = true)
include hc

theorem width_ok : width b (lower b j) = false := by
  have hi := h.highI hc
  have hw := h.highW hc
  have he := ((hw.sub h.lowQ (h.hf.edge.trans h.hf.remote).le).mul (hw.add hi))
  apply he.reject _ h.hf.width
  apply ((l2.mul (l1.sub hi F.It.le)).mul (l1.add h.lowQ)).add
  split
  · exact ((l1.sub hi F.It.le).clip h.highPart).pow 2
  · exact (show Lo 0 0 by simpa using Lo.nat 0).weaken (sq_nonneg _)

end Inside
end
end SPR.N9.ShortGap

