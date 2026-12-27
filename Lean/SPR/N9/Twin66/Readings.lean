import SPR.N9.Twin66.Charge
import SPR.N9.Twin66.Budget

/-!
# The short-window implication keeps the exact early roots
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Quotient

variable (B : Quotient L) (I : Plot L)

theorem origin :
    (L.u*L.v)^2*B.q.eval 0 = (L.x*L.y)^2 * L.τ^2*I.g*L.w^2 := by
  have h := B.read 0
  rw [L.gap,I.real] at h
  simp only [Frame.U,Frame.T,Frame.V,Frame.core] at h
  linarith only [h]

end Quotient

namespace Marked

variable (T : Marked L) (I : Plot L) (B : Quotient L)

theorem lower :
    let G := T.distances I
    G.R*(G.R-G.X*G.Y*G.ℓ*(1+G.e*G.ℓ/2))*G.A^2*(L.v+I.g)*(L.w-L.v)^2 <
      G.b^2*B.q.eval L.v := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  have he := Chord66.lower K B.read
  dsimp only
  rw [T.radius,T.e_eq]
  simp only [distances]
  unfold Chord66.correction Frame.V Plot.Y Frame.core at he
  rw [show (L.v-L.x)*(L.v-L.y) = (L.x-L.v)*(L.y-L.v) by ring,
    show (L.u-I.β)/(2*(L.l-L.v)) = (L.u-I.β)*(1/(L.l-L.v))/2 by
      have := sub_pos.mpr L.vl
      field_simp] at he
  linarith only [he]

theorem short_window (hs : 5 ≤ 7*(L.h-L.v)) :
    B.q.eval L.v < (T.m-L.v)^2*L.v*(1+L.W.coeff 4) +
       ((T.m-L.v)/(T.m*L.p))^2 * B.q.eval 0 := by
  have h := lt_of_not_ge (fun h => hs.not_gt ((T.upper B).2 h))
  unfold bar at h
  have hv := L.vpos
  have hm := T.pin.pos
  have hp := L.pp
  change 0 < T.m at hm
  field_simp at h ⊢
  linarith only [h]

end Marked

end
end SPR.N9.Twin66
