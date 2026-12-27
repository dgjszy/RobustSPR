import SPR.N9.Single.Slope
import SPR.N9.Pane.Sound
import SPR.N9.Pane.Cover

/-!
# Price of the final single mark on either shifted chart
-/
namespace SPR.N9.Single
noncomputable section

open SPR.N8

variable (C : Pole44.Chart) {L : SPR.N8.Twin.Pair} (H : C.Fact L)

include H in
theorem small : L.p*(C.h+C.j) ≤ 2*L.m*C.h*C.j := by
  by_contra! h
  obtain ⟨σ,ht⟩ := tests C H h
  exact Pane.refute Pane.Cell.cover ht

def contact : Contact := by
  refine ⟨C.fiveLayout,L,C.W,C.E,C.cost false,C.weight false,C.cp _,C.wt _,
    C.width false,C.width true,small C H,?_,?_⟩
  · intro t ht
    exact nonneg_of_mul_nonneg_right
      ((C.full H t).symm.trans_ge ((C.sheet false true).nonneg _ ht.le)) (C.sp false)
  exact (mul_eq_zero.mp ((C.full H C.p).symm.trans C.at_p)).resolve_left (C.sp _).ne'

include H

/-- Both conclusions in (460) hold for the same residual and final mark. -/
theorem bounds :
    L.p*(C.h+C.j) ≤ 2*L.m*C.h*C.j ∧ C.p < 2*C.j-C.y :=
  ⟨small C H,(contact C H).near⟩

end
end SPR.N9.Single
