import SPR.N9.Neg66.Quadratic

/-!
# Give the entire fourth-degree contribution to the residual
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

def xi₀ (q o i v a : ℝ) :=
  1-2*i+a*(2*q-1-q*o)-4*(a*o)^2/9+(r q-r o+v/(1+v))*(a*q-i)*(1+v)^3

def q₀ (q o i v : ℝ) :=
  (1-q)*(1-o)/q*(r q-r o-i/(2*(1-q)^2)-2*(v/(1+v)))

def eps := S.κ-G.q
theorem ep : 0 < eps S := by
  unfold eps
  linarith only [gap_t S.toSource,tp G]

theorem eu : eps S < 1 := by
  unfold eps
  linarith only [S.kl,G.l1,G.qp]

theorem aR (G : Gaps) : G.a-G.R = G.a*(1-G.ω) := by rw [Gaps.R,mul_sub,mul_one]

theorem price_pos (G : Gaps) : 0 < (1-G.q)*(1-G.ω)/G.q :=
  div_pos (mul_pos (sub_pos.mpr G.q1) (sub_pos.mpr G.op)) G.qp

include S hn

theorem total :
    xi₀ G.q G.ω G.i G.V G.a < -xi G (L₀ G) := by
  have h : xi₀ G.q G.ω G.i G.V G.a <
      core G + side G*(G.B*(1+G.V)^3) := by
    have he : G.a*G.q-G.i = G.B := by linarith only [G.aq]
    rw [xi₀,he]
    change 1-2*G.i+G.a*(2*G.q-1-G.q*G.ω)-4*G.R^2/9+
        side G*G.B*(1+G.V)^3 < _
    unfold core
    linarith only [xy S,mul_pos G.ip G.yp,
      congrArg (fun x => (2-G.ω)*x) G.aq]
  exact h.trans (lt_trans (by
    exact add_lt_add_right
      ((mul_le_mul_of_nonneg_left (quartic S) (side_pos S hn).le).trans_lt
        (mul_lt_mul_of_pos_right (side_low S hn) (positive S))) _) (core_lt S))

theorem qpos : 0 < q₀ G.q G.ω G.i G.V := mul_pos (price_pos G) (base_pos S hn)

theorem signed_price :
    eps S/(1-eps S)*(-xi G (L₀ G)) < G.a*(1-G.q)*q₀ G.q G.ω G.i G.V := by
  have hx := neg_pos.mpr (opposite S (branch S hn))
  have hs : (G.a-G.R)*G.q*eps S/(1-eps S) ≤ S.c₀' := S.lower
  have hh : ((G.a-G.R)*G.q)*(eps S/(1-eps S)*(-xi G (L₀ G))) <
      ((G.a-G.R)*(1-G.q))^2*base G := by
    have ht : 0 < ((G.a-G.R)*(1-G.q))^2 :=
      pow_pos (mul_pos (sub_pos.mpr (Ra (G := G))) (sub_pos.mpr G.q1)) 2
    rw [←mul_assoc,←mul_div_assoc]
    have he : ((G.a-G.R)*(1-G.q))^2*gamma G S.a₀ < S.c₀'*xi G (L₀ G) := S.signed
    linarith only [he,mul_le_mul_of_nonneg_right hs hx.le,
      mul_lt_mul_of_pos_left (cheaper S hn) ht]
  apply lt_of_mul_lt_mul_left _ (mul_pos (sub_pos.mpr (Ra (G := G))) G.qp).le
  refine hh.trans_eq ?_
  change _ = _ * (G.a*(1-G.q)*((1-G.q)*(1-G.ω)/G.q*base G))
  have := G.qp
  rw [aR]
  field_simp

end
end SPR.N9.Neg66
