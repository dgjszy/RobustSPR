import SPR.N9.Quartet.InnerPin
import SPR.N9.Hermite66.Bound

/-!
# The two real sixth-band pins and a separate reference point
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)

/-- In the common frame L.m is a reference at the lower odd root. The pin
in this structure is the actual negative sixth-band contact. -/
structure Marked (L : Frame) where
  pin : Pin L.D 6 false
  ref : L.m = L.N
  unit : L.p - L.v = 1

theorem normalize {D : Data} (S : Strip D) (m : Pin D 6 false) :
    ∃ L : Frame, Nonempty (Marked L) := by
  have hv := S.a₂.right 4 (by decide) (by decide)
  have hp := S.right.left 4 (by decide) (by decide)
  obtain ⟨M,hs,h₁,h₂⟩ := Units.Change.choose S.ok (sub_pos.mpr (hv.trans hp))
  have hh := M.hp
  refine ⟨⟨M.move D,M.valid _ S.ok,h₁,h₂,M.pin S.first,M.pin S.a₁,M.pin S.a₂,
    M.pin S.b₁,M.pin S.b₂,D.z true false 2 / M.h,div_lt_div_of_pos_right S.hN hh,
    le_rfl,1,le_rfl,M.pin S.right,M.pin S.last⟩,⟨⟨M.pin m,rfl,?_⟩⟩⟩
  change S.right.t / M.h - S.a₂.t / M.h = 1
  rw [← sub_div,← hs,div_self hh.ne']

namespace Marked
variable {L : Frame} (A : Marked L)

abbrev m := A.pin.t

theorem inside : L.N < A.m ∧ A.m < L.N₁ :=
  (Strip.mk L.ok L.first L.a₁ L.a₂ L.b₁ L.b₂ L.right L.last).inside A.pin

theorem hm : L.h < A.m := L.hm.trans_le (A.ref.le.trans A.inside.1.le)
theorem mp : A.m < L.p := A.inside.2.trans L.N₁p

/-- The left boundary is h and the right contact is p. -/
def window : Window :=
  ⟨L.u,L.v,L.h,A.m-L.h,L.p-A.m,L.up,L.uv,L.vy.trans L.yh,
    sub_pos.mpr A.hm,sub_pos.mpr A.mp⟩

theorem first : A.window.m = A.m := add_sub_cancel _ _
theorem last : A.window.p = L.p := by
  change L.h + (A.m-L.h+(L.p-A.m)) = L.p
  ring

end Marked

end
end SPR.N9.Twin66
