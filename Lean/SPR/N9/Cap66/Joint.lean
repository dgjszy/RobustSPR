import SPR.N9.Cap66.Surcharge

/-!
# The leading and constant terms share one fifth of the squared gain
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

theorem scaled :
    4*G.V^2*(pair G-amount G) ≤
      G.σ*(β G.R G.V*(2+G.V*n S)^2-(G.V*n S)^2)
        -2*(G.V*n S)*(G.V*S.c)-(G.V*S.c)^2+G.V*S.c*toll G.R G.V := by
  have h := difference S (large_const S)
  have := G.vp
  field_simp at h
  linarith only [h,mul_le_mul_of_nonneg_left (reduced_fee S) (cpos S).le]

include S

theorem large_bound (hv : 7/6 ≤ G.V) : pair G ≤ amount G+G.R^2/5 := by
  have hr := lower S
  have hu := (Ro S.toCoeffs).trans G.op
  have hn := mul_pos G.vp (np S)
  have hp : 0 ≤ room G.R G.V+2*(G.V*n S) :=
    add_nonneg ((by unfold β;positivity : 0 ≤ 4*β G.R G.V).trans (slope hr hu hv))
      (by positivity)
  have h := mul_le_mul (Short66.below_c S.toSource).le le_rfl hp
    (mul_pos G.vp (cpos S)).le
  have ht := mul_le_mul_of_nonneg_left (envelope hr hu hv hn.le) G.sp.le
  unfold room at h ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.vp)
  linarith only [h,ht,scaled S,sq_nonneg (G.V*S.c-8*G.R*G.V/9),sq_nonneg (G.V*G.R)]

/-- Both orientations, including either vanishing fourth coefficient. -/
theorem joint : pair G ≤ amount G+G.R^2/5 := by
  rcases le_total G.V (7/6) with h|h
  · exact small_bound S h
  exact large_bound S h

end
end SPR.N9.Cap66
