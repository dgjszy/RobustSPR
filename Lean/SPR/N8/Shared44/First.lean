import SPR.N8.Shared44.Reserve
import SPR.N8.Shared44.Node

/-!
# Exact cancellation of the first price units
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Shape

variable {G : Geometry} (Q : Shape G)

def correction (G : Geometry) := G.m+(1-G.m)/G.k

theorem correction_eq (G : Geometry) : correction G = ratioX G / G.u := by
  have hu := G.up
  have hx := G.xp
  have ht := G.tpos
  unfold correction Geometry.k Geometry.m ratioX
  field_simp
  unfold Geometry.u
  ring

theorem units (G : Geometry) :
    W G * multiplier G * G.H = G.g * correction G ^ 2 * G.b * (1 - G.b) := by
  have hh := G.pq
  have ht : G.t*(1+G.d) = 1 := by
    rw [Geometry.t,div_mul_cancel₀ _ (add_pos zero_lt_one G.dp).ne']
  have hb : G.B = G.z*G.q/G.b*shift G := rfl
  have hi := G.ip
  have hz := G.zp
  have hp := G.Up
  have hu := G.up
  have hv := G.bp
  rw [correction_eq,Geometry.g,Geometry.amp,hb]
  calc
    _ = (G.p*(1-G.z*G.q))*(G.t*(1+G.d))*(G.U/G.u)*
      (ratio G*shift G^2*ratioX G^2*G.l₀*G.H) := by
      unfold W multiplier
      ring
    _ = _ := by
      rw [hh,ht,Geometry.H,ratio]
      field_simp

variable [T : Q.Tight]
include T

theorem first (A : Q.Readings) :
    G.g * G.D * (G.m + (1 - G.m) / G.k) ^ 2 < G.H * (G.δ + G.V + G.m * G.F * G.ψ Q.σ) := by
  have hl := Q.lower A
  rw [Q.even_eq A,ev_node,neg_neg] at hl
  have hu := Q.upper_E A
  have hp := mul_pos (phi_pos G) (block_pos G)
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = W G*G.H*(multiplier G*(G.D*((1+G.b*G.K)*(1+G.b*G.N)))) := by
      rw [phi_block]
      have he := units G
      unfold correction at he
      linear_combination -(G.D*((1+G.b*G.K)*(1+G.b*G.N)))*he
    _ < W G*G.H*(block G*A.E (-G.b)) :=
      mul_lt_mul_of_pos_left hl (mul_pos (Wp G) G.Hp)
    _ < _ := by
      linarith only [mul_lt_mul_of_pos_right hu (mul_pos G.Hp (block_pos G))]

end Shape

end
end SPR.N8.Shared44
