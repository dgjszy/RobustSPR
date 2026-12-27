import SPR.N9.Cap66.Square

/-!
# Only the first origin estimate is needed on the unbounded strip
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

theorem low_first :
    G.low ≤ (G.V+2*G.R/3)^2*(2+G.V*n S)/(2*G.V) := by
  have hv := G.vp
  have hd := sub_pos.mpr G.dv
  have hx := G.xp
  have hy := G.yp
  have hw := G.wp
  have hf : (G.V-G.A)/(G.V-G.d) ≤ 1 :=
    (div_le_one hd).mpr (by linarith only [G.db,G.bA])
  have hz := add_pos one_pos (mul_pos hv hw)
  have hr := G.Rp
  have hh : (G.V+G.X)*(G.V+G.Y) ≤ (G.V+2*G.R/3)^2 := by
    linarith only [Neg66.xy S,mul_lt_mul_of_pos_left (Neg66.linear S).1 hv]
  rw [low,div_le_div_iff₀ hv (by positivity)]
  have h₁ := mul_le_of_le_one_left (mul_pos (add_pos hv hx) (add_pos hv hy)).le hf
  have h₂ : 2*(1+G.V*G.w) ≤ 2+G.V*n S := by
    linarith only [mul_lt_mul_of_pos_left ((Short66.wfree S.toSource).trans (free S)) hv]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans hh) (mul_pos hz hv).le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos (pow_pos (by positivity : 0 < G.V+2*G.R/3) 2) hv).le]

theorem large_const :
    G.constant ≤ G.σ*(β G.R G.V*(2+G.V*n S)^2/(4*G.V^2)) := by
  refine (Short66.endpoint_scale (low_first S)).trans_eq ?_
  have := G.vp
  unfold β
  field_simp
  ring

end
end SPR.N9.Cap66
