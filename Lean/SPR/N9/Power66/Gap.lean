import SPR.N9.Power66.Restore

/-!
# The exact late price contains both early-pole contributions
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

def debt (G : Gaps) := G.ℓ-2*G.w

include S

theorem reserve : G.g+G.q-G.i < debt G := by
  unfold debt
  linarith only [S.price,div_pos G.sp G.vp]

theorem lp : G.ℓ/U G.ℓ+debt G/(2-G.ℓ)+2*G.i ≤ L₀ G := by
  have hd : 0 < debt G := by linarith only [reserve S,G.gp,G.iq]
  have hl := sub_pos.mpr G.l1
  have hw : 0 < 1-G.w := by linarith only [Late66.two_w S.toSource]
  have hi := sub_pos.mpr (G.iq.trans G.q1)
  have hh := two G
  have h₁ : G.ℓ/U G.ℓ+debt G/(2-G.ℓ) ≤ r G.ℓ-r G.w := by
    have h₂ := mul_nonneg hd.le G.wp.le
    unfold debt at *
    unfold U r
    field_simp
    linarith only [h₂,mul_nonneg h₂ hl.le]
  have h₂ : G.i ≤ r G.i := by
    rw [r,le_div_iff₀ hi]
    linarith only [sq_nonneg G.i]
  unfold L₀
  linarith only [h₁,h₂]

theorem loss : G.δ*(1-time G) ≤ G.g+G.i := by
  have hv := G.vp
  rw [time,show 1-G.V/(1+G.V) = 1/(1+G.V) by field_simp;ring,
    mul_one_div,div_le_iff₀ (add_pos one_pos hv)]
  linarith only [S.early,mul_lt_of_lt_one_right (add_pos G.gp G.ip) G.y1]

theorem cover {x : ℝ} (hx : x ≤ G.q-G.i) :
    G.ℓ/U G.ℓ+x/(2-G.ℓ)+2*G.i ≤ L₀ G := by
  have hd : x ≤ debt G := by linarith only [reserve S,G.gp,hx]
  linarith only [lp S,div_le_div_of_nonneg_right hd (two G).le]

theorem move : G.ℓ/U G.ℓ+G.δ*(1-time G)/(2-G.ℓ) ≤ L₀ G := by
  have h : G.δ*(1-time G) ≤ debt G+2*G.i*(2-G.ℓ) := by
    linarith only [loss S,reserve S,G.iq,G.ip,mul_lt_of_lt_one_right G.ip G.l1]
  have hh := div_le_div_of_nonneg_right h (two G).le
  rw [add_div,mul_div_cancel_right₀ _ (two G).ne'] at hh
  linarith only [lp S,hh]

theorem rate_bound (j : ℕ) :
    Late66.star G (L₀ G) - (j:ℝ)*(1-time G) ≤ cash G j := by
  unfold cash A C Late66.star
  linarith only [move S]

end
end SPR.N9.Power66
