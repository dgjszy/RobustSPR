import SPR.N9.Neg66.Phi

/-!
# Paying for the interior error using the actual early-root separation
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

theorem adv (G : Gaps) : 0 < advance G :=
  mul_pos (mul_pos G.gp (add_pos G.vp G.yp)) (add_pos one_pos (mul_pos G.ip G.vp))

include S hn

theorem max_delta : G.δ < Neg66.cap G.V := by
  exact (delta_lt S hn).trans (mul_lt_mul_of_pos_right (small S (branch S hn))
    (add_pos (by norm_num) G.vp))

theorem delta_fee : 53*G.δ < 60*advance G := by
  have h : G.δ*(1-G.i*G.H) < advance G := by
    unfold advance
    exact S.start
  have hh := mul_lt_mul_of_pos ((it G).trans (small S (branch S hn))) (shortH S hn) G.ip
    (by norm_num)
  linarith only [h,mul_lt_mul_of_pos_left hh (Low66.dp G)]

theorem bill :
    9*G.δ*(1+G.δ/2)^3*(1+G.δ^2/16)^2 ≤
    2*advance G*phi G.V*(1-G.δ)^3 := by
  have hp := Low66.dp G
  have hv := max_delta S hn
  have ht : 0 < 1-Neg66.cap G.V := by
    unfold Neg66.cap
    linarith only [smallV S hn]
  have := hp.trans hv
  have he := adv G
  have hf : 0 < phi G.V := by unfold phi; linarith only [G.vp]
  calc
    _ ≤ 9*(60*advance G/53)*(1+Neg66.cap G.V/2)^3*(1+(Neg66.cap G.V)^2/16)^2 := by
      gcongr
      all_goals linarith only [delta_fee S hn,hv]
    _ ≤ 2*advance G*phi G.V*(1-Neg66.cap G.V)^3 := by
      linarith only [mul_le_mul_of_nonneg_left (charge G.vp (smallV S hn).le) he.le]
    _ ≤ _ := by gcongr

theorem early_ratio :
    (1-G.H)/(1-G.ℓ*turn G) ≤ 1/(1-G.δ) := by
  have ht := Middle66.below S.toSystem
  have hd := sub_pos.mpr ((mul_lt_of_lt_one_right G.lp ht).trans G.l1)
  rw [div_le_div_iff₀ hd (by linarith only [half S])]
  have hp := mul_lt_of_lt_one_left (G.hp.trans (Middle66.high G)) G.l1
  rw [turn_eq] at hp
  rw [turn_eq]
  linarith only [hp,mul_lt_mul_of_pos_right (shortH S hn) (Low66.dp G)]

end
end SPR.N9.Neg66
