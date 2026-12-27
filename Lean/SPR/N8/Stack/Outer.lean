import SPR.N8.Stack.Ceiling

/-!
# Bounds for the far root and width loss
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem highPart : Hi (part b) (F.G - F.q) :=
  ((h.highR.mul (h1.sub h.sl F.st.le)).div
    (l1.sub (h.highY.mul h.highG) (Screen.dt (F := F)).le)
    (sub_pos.mpr (Screen.dt (F := F)))).weaken (sub_pos.mpr h.hf.edge).le h.hf.outer

theorem highLimit : Hi (Test.limit b) F.G := by
  have hp := h.highR.add ((h.highY.mul h.highG).mul h.highPart)
  apply hp.weaken (F.qp.trans h.hf.edge).le
  have he := (le_div_iff₀ (sub_pos.mpr (Screen.dt (F := F)))).mp h.hf.outer
  rw [Scale.δ] at he
  rw [Scale.q] at he ⊢
  linarith only [he]

theorem highW : Hi (radius b) F.W :=
  (h.highV.mul (h.sh.add (h1.div h.dl F.dp))).weaken (F.rp.trans h.hf.high).le h.hf.mass

theorem width_ok (hi : Hi (inner b) F.I) : width b = false := by
  have he := ((h.highW.sub h.lowQ (h.hf.edge.trans h.hf.remote).le).mul (h.highW.add hi))
  apply he.reject _ h.hf.width
  apply ((l2.mul (l1.sub hi F.It.le)).mul (l1.add h.lowQ)).add
  split
  · exact ((l1.sub hi F.It.le).clip h.highPart).pow 2
  · exact (show Lo 0 0 by simpa using Lo.nat 0).weaken (sq_nonneg _)

end Inside

end Test

end
end SPR.N8.Stack
