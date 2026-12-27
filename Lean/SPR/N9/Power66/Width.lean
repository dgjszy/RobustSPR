import SPR.N9.Power66.Apply

/-!
# Use the physical coefficients as the five nonnegative weights
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

include S

theorem derivative :
    deriv G.width 1 =
      S.c₁+2*S.c₂*(G.V+1)+3*S.c₃*(G.V+1)^2+4*G.B*(G.V+1)^3 := by
  have he := funext S.expansion
  have h := (hasDerivAt_id' (1:ℝ)).const_add G.V
  have hh := ((((h.const_mul S.c₁).const_add S.c₀).add ((h.pow 2).const_mul S.c₂)).add
    ((h.pow 3).const_mul S.c₃)).add ((h.pow 4).const_mul G.B)
  rw [he]
  refine hh.deriv.trans ?_
  norm_num
  ring

theorem deriv_nonneg : 0 ≤ deriv G.width 1 := by
  have := S.h₁
  have := S.h₂
  have := S.h₃
  have := G.Bp
  have := G.vp
  rw [derivative S]
  positivity

theorem sum :
    toll G*(Late66.star G (L₀ G)*G.width 1-deriv G.width 1) ≤ t₀ G*G.width G.Y := by
  have ht : 1-time G = 1/(G.V+1) := by
    have hv := G.vp
    rw [time]
    field_simp
    ring
  have hv : v G = (G.V+G.Y)/(G.V+1) := by
    have hv := G.vp
    rw [v,ht,time]
    field_simp
    ring
  have hp := add_pos G.vp one_pos
  have hs (j : ℕ) (hj : j ≤ 4) :
      toll G*(Late66.star G (L₀ G)*(G.V+1)^j-(j:ℝ)*(G.V+1)^j/(G.V+1)) ≤
        (G.V+G.Y)^j*t₀ G := by
    have h := single S j hj
    rw [ht,hv,div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp j)] at h
    convert h using 1
    ring
  have hz := hs 0 (by decide)
  have h₁ := hs 1 (by decide)
  have h₂ := hs 2 (by decide)
  have h₃ := hs 3 (by decide)
  have h₄ := hs 4 (by decide)
  norm_num at hz h₁ h₂ h₃ h₄
  field_simp at h₁ h₂ h₃ h₄
  rw [derivative S,S.expansion,S.expansion]
  linarith only [mul_le_mul_of_nonneg_left hz S.h₀,mul_le_mul_of_nonneg_left h₁ S.h₁,
    mul_le_mul_of_nonneg_left h₂ S.h₂,mul_le_mul_of_nonneg_left h₃ S.h₃,
    mul_le_mul_of_nonneg_left h₄ G.Bp]

end
end SPR.N9.Power66
