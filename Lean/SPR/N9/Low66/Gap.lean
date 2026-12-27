import SPR.N9.Low66.Pair

/-!
# The pole separation pays for both refined comparisons
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

theorem dt_eq (h : G.q+t G < 1) : dt G = t G/((1-G.q)*(1-G.q-t G)) := by
  have h₁ := sub_pos.mpr G.q1
  have h₂ : 0 < 1-G.q-t G := by linarith only [h]
  unfold dt J r
  rw [← sub_sub]
  field_simp
  ring

theorem dt_lower (h : G.q+t G < 1) : 4*t G/(1-t G)^2*J G ≤ dt G := by
  have h₁ := sub_pos.mpr G.q1
  have h₂ : 0 < 1-G.q-t G := by linarith only [h]
  have h₃ : 0 < 1-t G := by linarith only [h,G.qp]
  rw [dt_eq h,J,r]
  have := tp G
  field_simp
  linarith only [sq_nonneg (1-t G-2*G.q)]

include S

theorem z_low (h : testSign G) : Z G < J G := by
  have hp := tp G
  have hk := small S h
  have hr : 1-3*t G > 0 := by linarith only [hk]
  have hz : 3*t G*J G ≤ dt G := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (jp G).le) (dt_lower (t1 S))
    have ht : 0 < 1-t G := by linarith only [hk]
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_one₀ ht.le (by linarith only [hp]) (n := 2)) hp.le,hp]
  apply lt_of_mul_lt_mul_left _ hr.le
  have hf := compare_all S (left hp hk)
  unfold testSign threshold at h
  linarith only [h,hf,hz]

theorem height_cap (h : testSign G) : C G ≤ Z G+dt G+21*time G/10 := by
  have hz := z_low S h
  have he := dt_lower (t1 S)
  have hp := tp G
  have hh := mul_le_mul_of_nonneg_left hz.le (by positivity : 0 ≤ 4*t G/(1-t G)^2)
  linarith only [hh,he,compare_all S (right hp (small S h))]

theorem sign_low (h : testSign G) : Z G < J G-time G/2 := by
  have hh := height_cap S h
  unfold testSign threshold at h
  linarith only [h,hh]

theorem delta_cap (h : testSign G) : C G < L₀ G+8*time G/5 := by
  have hs : S.a₀ < L₀ G := S.right
  linarith only [delta_bound S,hs,height_cap S h,sign_low S h]

end
end SPR.N9.Low66
