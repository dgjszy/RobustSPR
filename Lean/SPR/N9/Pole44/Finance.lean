import SPR.N9.Pole44.Rates

/-!
# Combining the chord and the actual early price
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8.Scale44
namespace Start
variable {G : Geometry} (E : Start G)
include E

omit E in
theorem alpha_upper : allowance G < 2 := by
  have h := (div_lt_one (sub_pos.mpr G.w1)).mpr (sub_lt_sub_right G.i1 G.w)
  unfold allowance
  linarith only [G.alpha1,h]

theorem small : G.w < 2/3 := by
  have hw := mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right G.wp G.rate_gt) G.ip
  have he := mul_lt_mul_of_pos_right
    ((mul_lt_of_lt_one_left E.alpha_pos G.mu1).trans (alpha_upper (G := G))) (sub_pos.mpr G.wa)
  have ht : G.w*G.b < 2*(1-G.w)*G.b := calc
    _ < G.w*G.i := mul_lt_mul_of_pos_left G.bi G.wp
    _ < _ := (hw.trans E.linear).trans
      (mul_lt_mul_of_pos_right (he.trans (by linarith only [G.a1])) G.bp)
  linarith only [lt_of_mul_lt_mul_right ht G.bp.le]

theorem V₃ : G.V < 3 := by
  rw [Geometry.V,div_lt_iff₀ (mul_pos G.bp (sub_pos.mpr G.w1))]
  linarith only [mul_lt_mul_of_pos_left E.small G.bp,G.wb]

theorem secondary : G.F < G.μ + (1-(1-G.b)*G.μ)*G.V := by
  have hb := G.bp
  have hw := sub_pos.mpr G.w1
  have hc := sub_pos.mpr G.c1
  have hh : G.c-G.w < (G.b-G.w)*(1-G.c)*G.μ := by
    apply lt_of_mul_lt_mul_left _ G.ap.le
    linarith only [E.chord_bound,mul_pos (mul_pos (mul_pos (sub_pos.mpr G.wb)
      (sub_pos.mpr G.a1)) G.cp) E.μp]
  unfold Geometry.F Geometry.U Geometry.V
  field_simp
  linarith only [hh]

theorem tariff :
    G.w * ((1-G.μ)/(G.b*G.μ) + 1/G.a) * ((G.i-G.w)/(G.b-G.w)) <
    allowance G * (1-G.w/G.a) := by
  have hp := E.μp
  have hb := G.bp
  have ha := G.ap
  have hw := sub_pos.mpr G.wb
  field_simp
  linarith only [mul_lt_mul_of_pos_left E.main hb,
    congrArg (fun x => G.w*x*(G.i-G.w)) G.mu_eq]

theorem full_rate :
    G.V*((1-G.μ)/G.μ*(G.i/G.b)+(G.i+G.b*G.z*allowance G)/G.a) < allowance G := by
  have hp := E.μp
  have hb := G.bp
  have ha := G.ap
  have hw := sub_pos.mpr G.w1
  unfold Geometry.V
  field_simp
  have ht := mul_lt_mul_of_pos_right E.linear hb
  have h : G.w*(G.a*(1-G.μ)+G.b*G.μ)*G.i < G.μ*allowance G*(G.a-G.w)*G.b^2 := by
    rw [← G.mu_eq]
    linarith only [ht]
  unfold Geometry.a at *
  linarith only [h]

end Start
end
end SPR.N9.Pole44
