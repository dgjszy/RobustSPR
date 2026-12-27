import SPR.N9.FreeRows.Combine

/-!
# Signed equations at the six actual contacts
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem sv : V.s < V.v := V.su.trans (V.ui.trans (V.iA.trans V.Av))
theorem oneH : 1 < V.h := V.oneK.trans V.kh
theorem hy : V.h < V.y := V.hn.trans V.ny
theorem yp : V.y < V.p := V.yj.trans V.jp
theorem pq : V.p < V.q := V.pN.trans (V.Nδ.trans V.δq)
theorem yl : V.y < V.l := V.yp.trans (V.pq.trans V.ql)
theorem oneY : 1 < V.y := V.oneH.trans V.hy
theorem oneL : 1 < V.l := V.oneY.trans V.yl
theorem oneN : 1 < V.N := V.oneY.trans (V.yp.trans V.pN)
theorem s1 : V.s < 1 := V.sv.trans V.v1

private theorem first_row {t : ℝ} (hz : V.Touch false false t)
    (hs : V.s < t) (ha : t ≠ V.A) (ht : t < 1) :
    V.J t * (t - V.A) * (V.N - t) =
      V.χ t * (t - V.i) * (V.Y - t) * (V.e * (V.O - t)) := by
  have he := V.combined hz (V.ξs.trans hs) (V.cs.trans hs)
    ha (ht.trans V.oneH).ne' (ht.trans V.oneL)
  simp only [toll,face,late,Bool.false_eq_true,if_false] at he
  linear_combination -he

theorem row_u : V.J V.u * (V.u - V.A) * (V.N - V.u) =
    V.χ V.u * (V.u - V.i) * (V.Y - V.u) * (V.e * (V.O - V.u)) :=
  V.first_row V.touch_u V.su (V.ui.trans V.iA).ne
    (V.ui.trans (V.iA.trans (V.Av.trans V.v1)))

theorem row_v : V.J V.v * (V.v - V.A) * (V.N - V.v) =
    V.χ V.v * (V.v - V.i) * (V.Y - V.v) * (V.e * (V.O - V.v)) :=
  V.first_row V.touch_v V.sv V.Av.ne' V.v1

theorem row_one : -V.J 1 * (V.k - 1) * (V.n - 1) =
    V.χ 1 * V.odd 1 * (1 - V.i) * (V.Y - 1) * (V.e * (V.O - 1)) := by
  have he := V.combined V.touch_x (V.ξs.trans V.s1) (V.cs.trans V.s1)
    (V.Av.trans V.v1).ne' V.oneH.ne' V.oneL
  simp only [toll,face,late,Bool.false_eq_true,if_false,if_true] at he
  linear_combination -he

theorem row_y : V.J V.y * (V.y - V.k) * (V.y - V.n) =
    V.χ V.y * V.angle V.y * V.odd V.y * (V.y - V.A) * (V.y - V.γ) * (V.δ - V.y) := by
  have hs := V.s1.trans V.oneY
  have he := V.combined V.touch_y (V.ξs.trans hs) (V.cs.trans hs)
    (V.Av.trans (V.v1.trans V.oneY)).ne' V.hy.ne V.yl
  simp only [toll,face,late,if_true] at he
  linear_combination he

private theorem final_row {t : ℝ} (hz : V.Touch false true t) (hp : V.p ≤ t)
    (hq : t ≤ V.q) : V.J t * (V.N - t) = V.χ t * V.angle t * (V.γ - t) * (V.δ - t) := by
  have ht := V.yp.trans_le hp
  have hs := V.s1.trans (V.oneY.trans ht)
  have ha := (V.Av.trans (V.v1.trans (V.oneY.trans ht))).ne'
  have he := V.combined hz (V.ξs.trans hs) (V.cs.trans hs)
    ha (V.hy.trans ht).ne (hq.trans_lt V.ql)
  simp only [toll,face,late,Bool.false_eq_true,if_false,if_true] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
  linear_combination -he

theorem row_p : V.J V.p * (V.N - V.p) = V.χ V.p * V.angle V.p * (V.γ - V.p) * (V.δ - V.p) :=
  V.final_row V.touch_p le_rfl V.pq.le

theorem row_q : V.J V.q * (V.N - V.q) = V.χ V.q * V.angle V.q * (V.γ - V.q) * (V.δ - V.q) :=
  V.final_row V.touch_q V.pq.le le_rfl


end SPR.N9.FreeRate.View
end
