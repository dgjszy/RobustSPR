import SPR.N9.Neg66.OriginValue

/-!
# A joint price with the width ratio eliminated exactly once
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

def impact (x : ℝ) := 4*x/9*(1+x/3)

def cost := 2*G.q*G.w+G.a*G.q*S.κ*(1+G.V*S.c) + G.a*G.V*S.c*(1+G.V*G.w)^2

include S

theorem corr : reduced G S.κ ≤ G.R*impact G.R*eps S := by
  have hp := G.Rp
  have he : 0 < S.κ := lt_trans G.qp (by linarith only [gap_t S.toSource,tp G])
  have hh : G.e*S.κ < G.R/3 := by
    linarith only [(linear S).2,mul_lt_of_lt_one_right G.ep (S.kl.trans G.l1)]
  have hs := mul_le_mul (by linarith only [xy S] : G.X*G.Y ≤ 4*G.R^2/9)
    (add_le_add_right hh.le 1) (add_pos one_pos (mul_pos G.ep he)).le
    (by positivity)
  change G.X*G.Y*eps S*(1+G.e*S.κ) ≤ _
  unfold impact
  linarith only [mul_le_mul_of_nonneg_right hs (ep S).le]

theorem paid :
    G.R*(G.R-reduced G S.κ) ≤ G.R^2*(1) ∧
    G.R^2 ≤ G.R*(G.R-reduced G S.κ)+G.R^2*impact G.R*eps S := by
  have hp : 0 < S.κ := lt_trans G.qp (by linarith only [gap_t S.toSource,tp G])
  have hh : 0 < reduced G S.κ :=
    mul_pos (mul_pos (mul_pos G.xp G.yp) (ep S)) (add_pos one_pos (mul_pos G.ep hp))
  constructor
  · linarith only [mul_pos G.Rp hh]
  linarith only [mul_le_mul_of_nonneg_left (corr S) G.Rp.le]

include hn

theorem joint :
    G.a < cost S + G.a*impact G.R*eps S +
      advance G*(2/(1-G.ω)+G.a*phi G.V) := by
  have hp := pow_pos G.Rp 2
  have hb : G.R^2 < G.M^2*G.leading+G.constant+
      G.R^2*advance G*phi G.V + G.R^2*impact G.R*eps S := by
    linarith only [(paid S).2,S.middle,reserve_le S hn]
  have h₁ := mul_lt_mul_of_pos_left hb (mul_pos G.ap (sq_pos_of_pos (fp G)))
  have h₂ : factor G^2 ≤ 1 := pow_le_one₀ (fp G).le (fu G)
  have hi : 0 < impact G.R := by have := G.Rp; unfold impact; positivity
  have hf := mul_pos (adv G) (phi_pos G)
  have he := ep S
  have ha := G.ap
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold cost
  rw [div_eq_mul_one_div (2:ℝ) (1-G.ω)]
  have h₃ := loss_factor S
  rw [div_eq_mul_one_div (2*advance G) (1-G.ω)] at h₃
  linarith only [h₁,charge_factor S,constant_scaled S,mul_le_mul_of_nonneg_left h₃ hp.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos (mul_pos hp ha) (add_pos hf (mul_pos hi he))).le]

end
end SPR.N9.Neg66
