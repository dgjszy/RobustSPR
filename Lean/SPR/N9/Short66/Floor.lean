import SPR.N9.Short66.Price

/-!
# Endpoint lower bound before truncating the true y-distance
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (D : Coeffs G)

private theorem correction :
    z G*G.Y^2*G.ℓ*(1+z G*G.Y*G.ℓ/(2*(1+z G))) < 2*targetY G := by
  have hx := zp (G := G)
  have hy := G.yp
  have hl := G.lp
  have h : z G*G.Y*G.ℓ < 1 := by
    rw [zY]
    exact (mul_lt_of_lt_one_right G.xp G.l1).trans (G.xy.trans G.y1)
  have hb : z G*G.Y*G.ℓ/(2*(1+z G)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith only [h,hx]
  have hp : z G*G.Y^2*G.ℓ < G.Y := by linarith only [mul_lt_mul_of_pos_right h hy]
  exact (mul_lt_mul_of_pos hp (by linarith only [hb] : 1+z G*G.Y*G.ℓ/(2*(1+z G)) < 2)
    (by positivity) (by norm_num)).trans_le (by linarith only [initial (G := G)])

include D

theorem first_price : price (z G) G.ℓ G.Y ≤ G.cost := by
  let A := z G*G.Y^2*G.ℓ*(1+z G*G.Y*G.ℓ/(2*(1+z G)))
  have he : G.X*G.Y*G.ℓ*(1+G.e*G.ℓ/2) ≤ A := by
    have hd := add_pos one_pos (zp (G := G))
    have hl := G.lp
    have hx := early_bound D
    have hy := G.yp
    unfold A
    rw [sq,mul_assoc (z G) G.Y G.Y |>.symm,zY]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (mul_pos G.xp hy) hl).le
    have h : G.e*G.ℓ/2 ≤ z G*G.Y*G.ℓ/(2*(1+z G)) := by
      field_simp at hx ⊢
      exact hx.le
    rw [zY] at h
    linarith only [h]
  have ht : A < 2*targetY G := correction
  have hb := below D
  change targetY G*(targetY G-A) ≤ _
  unfold cost
  linarith only [mul_pos (sub_pos.mpr hb)
    (show 0 < G.R+targetY G-A by linarith only [hb,ht]),mul_le_mul_of_nonneg_left he G.Rp.le]

theorem cost_lower (s : Zone) {y : ℝ} (hy : 0 < y) (hy' : y ≤ G.Y)
    (hl : G.ℓ*9 ≤ width s) (ht : y ≤ threshold s) :
    discount s G.ℓ y ≤ G.cost := by
  have hr := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' G.lp.le)
    (root_pos zp).le).trans (bounded D)
  exact (localPrice s zp zu hy G.lp hr hl ht).trans
    ((price_le zp zu hy hy' G.lp (bounded D)).trans (first_price D))

end
end SPR.N9.Short66
