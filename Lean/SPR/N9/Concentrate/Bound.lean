import SPR.N9.Concentrate.Fourth

/-!
# Uniform exclusion of a small combined price
-/
namespace SPR.N9.LastSeven.Scalar
noncomputable section

open Polynomial
variable {D p y P X Y R : ℝ}

theorem bound (hp : 0 < p) (hy : p < y) (hd : 0 < D)
    (hr : 0 < R) (hs : R < Y) (ht : Y < X) (hx : 1 < X)
    (ha : phi y R < 2*D/(1+2*D))
    (hb : D*(1+p)*(1+y) < p*(y*X-y))
    (hc : 1/(1+D)-y+p < 2*(phi y X+phi y Y)) :
    3/4*R < y*(X*Y) := by
  by_contra! he
  have hY := hr.trans hs
  have hX := hY.trans ht
  have h₀ := hp.trans hy
  have hu : y*X < 3/4 := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [he,mul_pos (mul_pos h₀ hX) (sub_pos.mpr hs)]
  have hl := lt_trans (lt_mul_of_one_lt_right h₀ hx) hu
  have ho := gap hp hy hl hd (hb.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right hu _) hp))
  let P := 3/4/y
  have hn : y*P = 3/4 := mul_div_cancel₀ _ h₀.ne'
  have hk : X < P := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    rwa [hn]
  have hw : X*Y ≤ P*R := by
    apply le_of_mul_le_mul_left _ h₀
    rwa [← mul_assoc y P,hn]
  have hv := slide h₀ (by rw [hn]; norm_num : y*P < 1) hX hY hk (ht.trans hk) hw
  have hz : phi y P = (3-4*y)/7 := by
    rw [phi,mul_sub,hn]
    ring
  rw [hz] at hv
  linarith only [ho,ha,hc,hv]

end
end SPR.N9.LastSeven.Scalar
