import SPR.N9.Power66.Gap

/-!
# A sign-safe bound for every ordinary monomial separately
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

def ratio (G : Gaps) := (G.ℓ-G.q)*(1-G.q*G.Y)/(1-G.q)^2

theorem ratio_pos (G : Gaps) : 0 < ratio G :=
  div_pos (mul_pos (sub_pos.mpr G.ql)
    (sub_pos.mpr ((mul_lt_of_lt_one_right G.qp G.y1).trans G.q1)))
    (pow_pos (sub_pos.mpr G.q1) 2)

theorem limit (big : Bool) (hf : Menu66.Fits big G.ℓ) : ratio G ≤ ceiling big G.ℓ := by
  have hq := sub_pos.mpr G.q1
  have hl := sub_pos.mpr G.l1
  have hh : ratio G ≤ (G.ℓ-G.q)/(1-G.q)^2 :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sub_nonneg.mpr G.ql.le) (sub_le_self _ (mul_pos G.qp G.yp).le))
      (sq_nonneg _)
  refine hh.trans ?_
  cases big
  · have he : 2*G.ℓ ≤ 1 := hf
    norm_num [ceiling,extra,N]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he G.qp.le,mul_pos G.lp (sq_pos_of_pos G.qp)]
  · norm_num [ceiling,extra,N]
    field_simp
    linarith only [sq_nonneg (1+G.q-2*G.ℓ)]

def toll (G : Gaps) := 2*(1-G.Y)*ratio G*G.Y*v G

theorem toll_pos (G : Gaps) : 0 < toll G :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr G.y1)) (ratio_pos G))
    G.yp) (vp G)

include S in
theorem single (j : ℕ) (hj : j ≤ 4) :
    toll G*(Late66.star G (L₀ G)-(j:ℝ)*(1-time G)) ≤ v G^j*t₀ G := by
  refine le_trans (mul_le_mul_of_nonneg_left (rate_bound S j) (toll_pos G).le) ?_
  rcases le_total (cash G j) 0 with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos (toll_pos G).le he).trans
      (mul_pos (pow_pos (vp G) j) (tp G)).le
  obtain ⟨big,hf⟩ : ∃ big, Menu66.Fits big G.ℓ := by
    rcases le_total (2*G.ℓ) 1 with hl|hl
    · exact ⟨false,hl⟩
    exact ⟨true,hl⟩
  apply le_trans _ (max_rate S big hf j hj)
  have hx := G.yp
  have hv := vp G
  have hy := sub_pos.mpr G.y1
  unfold toll
  gcongr
  exact limit big hf

end
end SPR.N9.Power66
