import SPR.N9.Cap66.Small

/-!
# Scale the simplex inequality with the same discounted R
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

theorem test (ht : G.V ≤ 7/6) :
    G.V*S.c*tail S ≤ 1/5 + S.c*(2*n S+S.c+G.V*n S^2)*(1+charge G)^2/4 := by
  have h := simple (charge_nn (G := G)) (cpos S).le (np S).le G.vp.le ht
    ((spent S).trans_lt (Power66.ell S))
  unfold simplex at h
  rw [spent S] at h
  norm_num [Cross.Cone.N] at h
  have := G.vp
  unfold tail k
  field_simp
  linarith only [h]

theorem apply_test (ht : G.V ≤ 7/6) :
    G.V*S.c*(G.R^2*tail S-n S^2/4)-S.c*(2*n S+S.c)/4 ≤ G.R^2/5 := by
  have hd := charge_nn (G := G)
  have hr := G.Rp
  have hh := cpos S
  have hn := np S
  have hv := G.vp
  have hx := pow_le_pow_left₀ (by positivity) (Power66.discounted S).le 2
  linarith only [mul_le_mul_of_nonneg_left (test S ht) (sq_nonneg G.R),
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ S.c*(2*n S+S.c+G.V*n S^2))]

include S in
theorem small_bound (ht : G.V ≤ 7/6) :
    pair G ≤ amount G+G.R^2/5 := by
  have hb : G.a*G.ℓ*G.V ≤ 1 :=
    (mul_le_mul ((mul_le_of_le_one_left G.lp.le (a1 S.toCoeffs).le).trans
      (Power66.ell S).le) ht G.vp.le (by norm_num)).trans (by norm_num)
  have hm := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (cpos S).le G.Bp)
    (sub_nonpos.mpr hb)
  have hd := difference S (small_const S)
  rcases le_total (G.R^2*tail S-n S^2/4) 0 with h|h
  · have := cpos S
    have := np S
    linarith only [hd,hm,mul_nonpos_of_nonneg_of_nonpos G.sp.le h,
      sq_nonneg G.R,show 0 < S.c*(2*n S+S.c) by positivity]
  linarith only [hd,hm,apply_test S ht,
    mul_le_mul_of_nonneg_right (Short66.below_c S.toSource).le h]

end
end SPR.N9.Cap66
