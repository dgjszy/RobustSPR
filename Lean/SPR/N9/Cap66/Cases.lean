import SPR.N9.Cap66.Cost

/-!
# The actual signs give two independent affine lower bounds
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

include S

theorem neg_bound (hr : rate G ≤ 0) :
    n₀ G < (k G-charge G)*G.R+rate G*(G.R*charge G) := by
  have hh : G.R*charge G ≤ value G := by
    refine le_trans ?_ (bottom S)
    rw [←scale]
    exact mul_le_mul_of_nonneg_right (Ra (G := G)).le charge_nn
  unfold n₀
  linarith only [late_cost S,coefficient S,terms (G := G),
    mul_le_mul_of_nonpos_left hh hr,mul_lt_mul_of_pos_right (more_i S) (sub_pos.mpr G.y1)]

theorem pos_bound (hr : 0 < rate G) : n₁ G < (k G-charge G)*G.R := by
  unfold n₁
  linarith only [late_cost S,coefficient S,terms (G := G),
    mul_lt_mul_of_pos_left (top S) hr,mul_pos G.ip (sub_pos.mpr G.y1),
    mul_le_mul_of_nonneg_right (cut_upper S) (sub_nonneg.mpr G.y1.le)]

theorem easy (h : rate G ≤ 0) : n₀ G < (k G-charge G)*G.R := by
  linarith only [neg_bound S h,mul_nonpos_of_nonpos_of_nonneg h
    (mul_nonneg G.Rp.le (charge_nn (G := G)))]

theorem hard (h : rate G ≤ 0) :
    n₀ G < (k G-charge G+(5/2-G.ℓ/Power66.U G.ℓ)*charge G)*G.R := by
  have hh : rate G ≤ 5/2-G.ℓ/Power66.U G.ℓ := by
    have hu := cut_upper S
    unfold cut at hu
    linarith only [hu,G.ip,height S,div_nonneg (charge_nn (G := G)) (Power66.two G).le]
  linarith only [neg_bound S h,
    mul_le_mul_of_nonneg_right hh (mul_nonneg G.Rp.le (charge_nn (G := G)))]

end
end SPR.N9.Cap66
