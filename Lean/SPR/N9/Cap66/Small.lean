import SPR.N9.Cap66.Head

/-!
# The second origin reading in the bounded V regime
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

def tail := ((1+k G*G.V)*((2+G.V*(n S+charge G))/(2*(1+G.V)))^2)^2

theorem kp (G : Gaps) : 0 < k G := by unfold k;linarith only [G.l1]

theorem small_const : G.constant ≤ G.σ*(G.R^2*tail S) := by
  have hv := G.vp
  have hp := G.ip
  have hu := G.wp
  have hq := G.qp
  have hr := G.Rp
  have ha := G.ap
  have h₁ : G.low ≤ (G.R+G.a*G.V)*(1+Short66.budget S.toSource*G.V/2)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+G.V*G.i by positivity)
    refine (Neg66.low_bound S).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (Short66.product S.toSource)
      (by positivity : 0 ≤ G.R+G.a*G.V)]
  have h₂ : Short66.budget S.toSource < n S+charge G := by
    unfold n Short66.budget
    linarith only [G.gp]
  have hb := Short66.np S.toSource
  have hn := np S
  have ht := charge_nn (G := G)
  have hk := kp G
  have h₃ : G.low ≤ G.R*(1+k G*G.V)*(1+G.V*(n S+charge G)/2)^2 :=
    h₁.trans (mul_le_mul (by linarith only [mul_lt_mul_of_pos_right (coefficient S) hv])
      (pow_le_pow_left₀ (by positivity)
        (by linarith only [mul_lt_mul_of_pos_right h₂ hv]) 2) (by positivity) (by positivity))
  refine (Short66.endpoint_scale h₃).trans_eq ?_
  unfold tail
  congr 2
  rw [←mul_pow]
  congr 1
  field_simp

end
end SPR.N9.Cap66
