import SPR.N9.Neg66.Real

/-!
# Recover the strict height and the normalized price coordinate
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

open Set

def z (G : Gaps) := t G/budget G.q

theorem budget_pos (G : Gaps) : 0 < budget G.q :=
  div_pos (mul_pos G.qp (sub_pos.mpr G.q1)) (add_pos one_pos G.qp)

theorem zt (G : Gaps) : z G*budget G.q = t G := div_mul_cancel₀ _ (budget_pos G).ne'

include S hn

theorem price : t G < budget G.q := Low66.short S (branch S hn)

theorem tested : 0 ≤ limit G.q ∧ 0 ≤ test G.q (z G) G.V :=
  tables ⟨G.qp.le,G.q1.le⟩
    ⟨(div_pos (tp G) (budget_pos G)).le,((div_lt_one (budget_pos G)).mpr (price S hn)).le⟩
    ⟨G.vp.le,(smallV S hn).le⟩

theorem y_bound : G.Y < high G.q := by
  have hi := (it G).trans (price S hn)
  rw [budget,lt_div_iff₀ (add_pos one_pos G.qp)] at hi
  have ha : G.a+G.R*(G.q-G.i) < 1 := by
    linarith only [gain S.toCoeffs,mul_nonneg G.vp.le G.Bp]
  apply lt_trans (yR S.toCoeffs)
  rw [high,lt_div_iff₀ (botp G.qp)]
  norm_num [up,bot,Cross.Cone.N]
  have hh : G.R < G.a*G.q := mul_lt_mul_of_pos_left (omega S hn) G.ap
  linarith only [mul_lt_mul_of_pos_left ha (mul_pos G.qp (add_pos one_pos G.qp)),
    mul_lt_mul_of_pos_right hh (add_pos one_pos G.qp),mul_lt_mul_of_pos_left hi
      (mul_pos G.Rp G.qp)]

theorem shortH : G.H < 2/3 := by
  by_contra! h
  have hb := price S hn
  have hz := smallBudget G.qp
  have hd : G.δ < budget G.q*(G.H+1) := by
    have hp : G.δ < t G*(G.V+G.Y) := S.early
    exact hp.trans (mul_lt_mul_of_pos hb (by linarith only [G.yh,smallV S hn])
      (tp G) (add_pos G.hp one_pos))
  have hp : 0 < 1-budget G.q*(G.H+5/3) := by
    linarith only [mul_lt_mul_of_pos_right hz (by linarith only [G.hp] : 0 < G.H+5/3),G.h1]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hp.le,mul_lt_mul_of_pos_left hd G.hp,
    delta_Y G,y_bound S hn,Neg66.short G.qp (tested S hn).1]

end
end SPR.N9.Neg66
