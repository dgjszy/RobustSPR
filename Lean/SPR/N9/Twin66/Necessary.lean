import SPR.N9.Twin66.Endpoints

/-!
# A short window would have to be paid by the two endpoint terms
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Marked
variable (T : Marked L) (I : Plot L)

theorem short (h : 5 ≤ 7*(T.distances I).H) :
    let G := T.distances I
    G.cost < G.M^2 * G.leading + G.constant := by
  obtain ⟨B⟩ := quotient L
  let G := T.distances I
  have hp := mul_pos (mul_pos (pow_pos G.Ap 2) (add_pos L.vpos I.gp))
    (pow_pos (sub_pos.mpr (L.vp.trans L.pw)) 2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,mul_assoc ((T.distances I).M^2),T.leading,T.constant I B]
  have hl := T.lower I B
  have hs := mul_lt_mul_of_pos_left (T.short_window B h) (pow_pos G.bp 2)
  change G.cost*G.A^2*(L.v+I.g)*(L.w-L.v)^2 < G.b^2*B.q.eval L.v at hl
  change G.cost*(G.A^2*(L.v+I.g)*(L.w-L.v)^2) <
    G.M^2*(G.b^2*L.v*(1+L.W.coeff 4)) + G.b^2*((T.m-L.v)/(T.m*L.p))^2*B.q.eval 0
  change _ < G.b^2*(G.M^2*L.v*(1+L.W.coeff 4) +
    ((T.m-L.v)/(T.m*L.p))^2*B.q.eval 0) at hs
  linarith only [hl,hs]

end Marked

end
end SPR.N9.Twin66
