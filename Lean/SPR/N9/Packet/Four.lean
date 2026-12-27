import SPR.N9.Packet.Source
import SPR.N9.Hub.Single

/-!
# A double fourth cell gives the same neighbouring spectral factor
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio SPR.N8

noncomputable section

variable (L : Layout 3)


theorem no_middle (a : Pin L.D 4 false) (b : Pin L.D 4 true) : False := by
  let B : Hub.Block := ⟨L.D,Hub.short L.valid,L.m₁,L.m₂,L.late,L.last,a,b⟩
  obtain ⟨P,hP⟩ := L.source
  obtain ⟨A,hA,hS⟩ := B.actual L.valid
  suffices Nonempty (Twin.Neighbour P) by
    obtain ⟨F⟩ := this
    exact F.conflict
  apply Twin.from_four A P hS
  all_goals rw [hA,hP]
  all_goals try rfl
  exact B.β'k

end
end SPR.N9.Short.Layout

