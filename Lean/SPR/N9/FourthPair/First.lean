import SPR.N9.FourthPair.Reserve
import SPR.N9.FourthPair.Node

/-!
# The upper reading and the lower charge in the same units
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

theorem first (A : Q.Readings) :
    G.g * (G.m + (1 - G.m) / G.k) ^ 2 < G.H * (G.δ + G.V + G.m * G.F * G.ψ ((1 + G.J) / 2)) := by
  have hl := Q.lower A
  rw [Q.even_eq A,ev_node,neg_neg] at hl
  have hu := Q.upper_E A
  have hp := mul_pos (zero_lt_one.trans Q.phi1') (block_pos G)
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = W G * G.H * (multiplier G * (((1 + G.b * G.K) * (1 + G.b * G.N) * (1 + G.b * Q.o)))) := by
      rw [weight,mul_right_comm (φ G) (1 + G.b * Q.o),phi_block]
      have he := units G
      unfold correction at he
      linear_combination -(((1 + G.b * G.K) * (1 + G.b * G.N) * (1 + G.b * Q.o))) * he
    _ < W G * G.H * (block G * A.E (-G.b)) :=
      mul_lt_mul_of_pos_left hl (mul_pos (Wp G) G.Hp)
    _ < _ := by
      linarith only [mul_lt_mul_of_pos_right hu (mul_pos G.Hp (block_pos G))]


end Tail

end
end SPR.N9.FourthPair

