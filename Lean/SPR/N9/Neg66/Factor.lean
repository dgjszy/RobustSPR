import SPR.N9.Neg66.Square

/-!
# A common scale for the actual first pin and the quartic charge
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

def factor (G : Gaps) := min 1 (G.ω/G.M)
theorem fp (G : Gaps) : 0 < factor G := lt_min one_pos (div_pos G.op₀ G.mp₀)
theorem fu (G : Gaps) : factor G ≤ 1 := min_le_left _ _
theorem fm (G : Gaps) : factor G*G.M ≤ G.ω :=
  (le_div_iff₀ G.mp₀).mp (min_le_right _ _)
theorem phi_pos (G : Gaps) : 0 < phi G.V := by unfold phi; linarith only [G.vp]

include S

theorem loss_factor : G.a*(1-factor G^2) ≤ 2*advance G/(1-G.ω) := by
  have hs := sub_pos.mpr G.op
  rw [le_div_iff₀ hs]
  have h : G.a*(1-factor G)*(1-G.ω) ≤ advance G := by
    rcases le_total 1 (G.ω/G.M) with he|he
    · rw [factor,min_eq_left he]
      linarith only [adv G]
    rw [factor,min_eq_right he]
    have hh := S.saved
    rw [aR] at hh
    have hm := G.mp₀
    field_simp
    linarith only [hh]
  linarith only [h,mul_nonneg (mul_pos G.ap hs).le (sq_nonneg (1-factor G))]

theorem charge_factor :
    G.a*factor G^2*(G.M^2*G.leading) ≤
    G.R^2*(2*G.q*G.w+G.a*G.q*S.κ*(1+G.V*S.c)) := by
  have hh : G.unitFee ≤ 2*G.w+G.a*S.κ*(1+G.V*S.c) := by
    linarith only [S.fee,mul_pos G.sp G.wp]
  have hv := G.ap
  have ht := Short66.leading_pos G
  have h₁ := pow_le_pow_left₀ (mul_pos (fp G) G.mp₀).le (fm G) 2
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos hv ht).le
  have he : G.leading ≤ G.a*G.q*(2*G.w+G.a*S.κ*(1+G.V*S.c)) := by
    rw [G.bulkFee]
    exact mul_le_mul_of_nonneg_left hh (mul_pos G.ap G.qp).le
  unfold Gaps.R
  linarith only [h₂,mul_le_mul_of_nonneg_left he (mul_pos G.ap (sq_pos_of_pos G.op₀)).le]

end
end SPR.N9.Neg66
