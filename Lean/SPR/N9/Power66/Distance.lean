import SPR.N9.Power66.Root

/-!
# The square multiplier forces the last root beyond the cap
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

include S

theorem compare :
    ((G.a-G.R)*(1-G.q))^2*(2*(W G-Z G)) <
      (G.a-G.R*G.ℓ)*(G.ℓ-G.q)*(1+G.d)/(1+G.ℓ*G.d)*xi G (L₀ G) :=
  (mul_le_mul_of_nonneg_left (Menu66.positive S).1.le (sq_nonneg _)).trans_lt
    (S.signed.trans (mul_lt_mul_of_pos_right S.upper (positive S)))

theorem position : 3 < (4-G.ℓ)*G.ω := by
  have h := compare S
  have h₁ := sub_pos.mpr G.op
  have h₂ := sub_pos.mpr G.y1
  have h₃ := add_pos one_pos (mul_pos G.lp G.dp)
  have id : W G-Z G = (G.ω-G.Y)/((1-G.ω)*(1-G.Y)) := by
    unfold W Z r
    field_simp
    ring
  rw [id,Gaps.R,show G.a-G.a*G.ω=G.a*(1-G.ω) by ring] at h
  have ha := G.ap
  field_simp at h
  have h₄ := sub_pos.mpr (G.op.trans_le le_rfl)
  have h₅ := sub_pos.mpr ((mul_lt_of_lt_one_right G.op₀ G.l1).trans G.op)
  have h₆ := sub_pos.mpr G.q1
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (mul_pos
    (sq_pos_of_pos h₆) ha) (sub_pos.mpr G.yo)) h₃).le
  linarith only [h,mul_le_mul_of_nonneg_left (late S) h₅.le]

end
end SPR.N9.Power66
