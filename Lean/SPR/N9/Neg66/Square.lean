import SPR.N9.Neg66.Cap

/-!
# Completing the square before forgetting the first contact distance
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

def aux (G : Gaps) := (1+G.e/G.H)*(turn G-G.X)
theorem aux_pos (G : Gaps) : 0 < aux G :=
  mul_pos (add_pos one_pos (div_pos G.ep G.hp))
    (sub_pos.mpr (G.xy.trans (G.yh.trans (Middle66.high G))))

include S

theorem aux_order : aux G ≤ G.H*(1+G.δ/2)*(1+G.δ^2/16) := by
  have hh := G.hp
  have hd := Low66.dp G
  have he := div_le_div_of_nonneg_right (ex S.toCoeffs).le hh.le
  have h := G.xy.trans (G.yh.trans (Middle66.high G))
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right he 1)
    (sub_nonneg.mpr h.le)) ?_
  rw [turn_eq]
  field_simp
  linarith only [sq_nonneg (4*G.X-G.H*G.δ),mul_pos (pow_pos hh 2) (pow_pos hd 3)]

theorem aux_raised :
    aux G ≤ G.R/(1-G.δ)*(1+G.δ/2)*(1+G.δ^2/16) := by
  have hd := Low66.dp G
  have hh : G.H < G.R/(1-G.δ) :=
    (lt_div_iff₀ (by linarith only [half S])).mpr ((delta_Y G).trans_lt (yR S.toCoeffs))
  exact le_trans (aux_order S) (by gcongr)

include hn

theorem reserve_le : reserve G ≤ G.R^2*advance G*phi G.V := by
  have hd := Low66.dp G
  have hh : 0 < 1-G.δ := by linarith only [half S]
  have ht := aux_pos G
  have hv := G.Rp
  rw [reserve,mul_assoc _ ( (1+G.e/G.H)^2 ),←mul_pow]
  apply le_trans (b := 1/(1-G.δ)*(1+G.δ/2)*
    (G.R/(1-G.δ)*(1+G.δ/2)*(1+G.δ^2/16))^2*(9*G.δ/2))
  · change _ * (aux G)^2 * _ ≤ _
    gcongr ?_ * _ * ?_^2 * _
    · exact early_ratio S hn
    · exact aux_raised S
  have hb := bill S hn
  field_simp
  linarith only [hb]

end
end SPR.N9.Neg66
