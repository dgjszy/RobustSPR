import SPR.N8.Twin.Conflict
import SPR.N8.Twin.Seventh
import SPR.N8.Twin.Physical

/-!
# Both terminal configurations on the true oriented spectrum
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} (W : Witness K) {d : Bool} {a b u v x y : Fin W.chart.rows}

theorem impossible (h : Pattern W.chart W.left W.right d a b u v x y)
    {p q z : Fin W.chart.rows}
    (ht : cell W.chart W.left W.right d z = 7 ∨
      Central.Pattern W.chart W.left W.right d u v x y p q) : False := by
  have R : W.Regular := ⟨h.1,h.2.1⟩
  obtain ⟨P,hP⟩ := physical R h
  suffices Nonempty (Neighbour P) by
    obtain ⟨F⟩ := this
    exact F.conflict
  rcases ht with hz|hh
  · have he := W.atNode_zero d z
    dsimp only at he
    rw [hz] at he
    refine from_seven P (t := W.atNode d z) ?_ he
    rw [hP]
    exact (R.compare d z 6).1.mpr (by rw [hz]; decide)
  · obtain ⟨A,hA,hs⟩ := Central.actual_spectrum W R hh
    apply from_four A P hs
    all_goals rw [hA,hP]
    all_goals try rfl
    exact W.band_lt d (by decide : rootIndex 3 false < rootIndex 4 false)

end
end SPR.N8.Twin
