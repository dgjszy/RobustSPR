import SPR.N8.Upper566.Spacing
import SPR.N8.Late566.Radius

/-!
# A strict bound on the actual upper quadratic from the last two nodes
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

def window : Late566.Window :=
  ⟨R.a, R.b, R.c, R.d, R.z, R.j, R.p, R.q, R.L, R.D, R.o, R.ap, R.ab, R.bc,
    R.cs.trans R.sd, R.dx.trans R.xz, R.zj, R.jp, R.pq, V.distance, R.op, R.dd,
    R.dw.coeff, R.dw.pos⟩

theorem gapEq (x : ℝ) : V.window.num x - V.window.den x = R.K x := by
  change R.P R.L x - x * ((x - R.c) * (x - R.d) * (x - R.j)) * R.gap x = _
  unfold Reading.K Frame.T Lower44.cubic
  ring

/-- The original constant term dominates the product of the center with p. -/
theorem radius : R.L.m * R.p < R.L.p := by
  apply V.window.radius
  · intro x hx
    rw [← sub_nonneg, V.gapEq]
    exact V.top x (R.pp.trans_le hx.1)
  · rw [← sub_eq_zero, V.gapEq]
    exact V.right
  · rw [← sub_eq_zero, V.gapEq]
    exact V.endPt

end Reading.Valid

end
end SPR.N8.Upper566
