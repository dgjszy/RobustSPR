import SPR.N8.Twin.Parameters

/-!
# Lengths before passing to the four scalar coordinates

All entries are in the original frequency-squared units. T is the
first gap c−b and h is the distance from c to the third even root.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

/-- Hypotheses using the actual distance h in the width estimate W. -/
structure Budget where
  A : ℝ
  T : ℝ
  U : ℝ
  V : ℝ
  K : ℝ
  W : ℝ
  h : ℝ
  E : ℝ
  tp : 0 < T
  ta : T < A
  up : 0 < U
  uv : U < V
  vk : V < K
  ep : 0 ≤ E
  area : U*V < A*T
  mass : W*T*h = (A+T)*(U*V)
  height : U+K+T < h
  room : U+K+T + 2*Real.sqrt ((U+T)*(K+T)) < W
  boost : (U+T)*(K+T) < (h-(U+K+T))*(W-(U+K+T))
  basic : 1/T < 2/(U+T)+2/(V+T)+4/(V+K+2*T)+5/(A-T)
  extra : 0 < E → E ≤ 2*(W-(U+K+T))/5 ∧
    1/T < 2/(U+T)+2/(V+T)+4/(A-T)+1/(K+T+2*E)-1/(W+T)

namespace Budget

variable (B : Budget)

theorem vp : 0 < B.V := B.up.trans B.uv
theorem kp : 0 < B.K := B.vp.trans B.vk
theorem ap : 0 < B.A := B.tp.trans B.ta
theorem fp : 0 < B.A + B.T := add_pos B.ap B.tp
theorem dp : 0 < B.K + B.T := add_pos B.kp B.tp
theorem ip : 0 < B.U + B.T := add_pos B.up B.tp
theorem hp : 0 < B.U + B.K + B.T := add_pos (add_pos B.up B.kp) B.tp
theorem base : B.U + B.K + B.T < B.W := by
  linarith only [B.room,Real.sqrt_nonneg ((B.U+B.T)*(B.K+B.T))]
theorem wp : 0 < B.W := B.hp.trans B.base

theorem narrow : B.K + B.T < B.A + B.T := by
  by_contra! he
  have h₁ : B.A+B.T < B.W := by linarith only [B.base,B.up,he]
  have h₂ : B.A+B.T < B.h := by linarith only [B.height,B.up,he]
  have ht := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h₁
    (show B.A ≤ B.h by linarith only [B.tp,h₂]) B.ap B.wp.le
  linarith only [mul_lt_mul_of_pos_right ht B.tp,B.mass,mul_lt_mul_of_pos_left B.area B.fp]

theorem span : 8 * B.T < B.A + B.T := by
  let z := Real.sqrt (B.U*B.K)
  have hz : z^2 = B.U*B.K := Real.sq_sqrt (mul_pos B.up B.kp).le
  have hp : 0 < z := Real.sqrt_pos.mpr (mul_pos B.up B.kp)
  have ha : 2*z ≤ B.U+B.K := by
    apply le_of_sq_le_sq _ (add_pos B.up B.kp).le
    linarith only [hz,sq_nonneg (B.U-B.K)]
  have hb : z ≤ Real.sqrt ((B.U+B.T)*(B.K+B.T)) :=
    Real.sqrt_le_sqrt (mul_le_mul (le_add_of_nonneg_right B.tp.le)
      (le_add_of_nonneg_right B.tp.le) B.kp.le B.ip.le)
  have hc : 4*z < B.W := by linarith only [B.room,ha,hb,B.tp]
  have hd : 2*z < B.h := by linarith only [B.height,ha,B.tp]
  have ht : 8*(B.U*B.V)*B.T < (B.A+B.T)*(B.U*B.V) := by
    have hh := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hc hd.le (by positivity) B.wp.le
    have hj : 8*(B.U*B.V) < B.W*B.h := by
      linarith only [mul_lt_mul_of_pos_left B.vk B.up,hz,hh]
    linarith only [mul_lt_mul_of_pos_right hj B.tp,B.mass]
  apply lt_of_mul_lt_mul_right _ (mul_pos B.up B.vp).le
  linarith only [ht]

theorem size : B.U / B.T ≤ 6 := by
  rw [div_le_iff₀ B.tp]
  by_contra! hh
  have ha : 36*B.T < B.A := by
    apply lt_of_mul_lt_mul_right _ B.tp.le
    have h := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hh (hh.trans B.uv).le
      (mul_pos (by norm_num) B.tp) B.up.le
    linarith only [B.area,h]
  have ht := B.tp
  have aux (a b c : ℝ) (hc : 0 < c) (hb : 0 < b) (he : a*B.T ≤ c*b) :
      a/b ≤ c/B.T := (div_le_div_iff₀ hb ht).mpr he
  have h₁ := aux 2 (B.U+B.T) (2/7) (by norm_num) B.ip (by linarith only [hh])
  have h₂ := aux 2 (B.V+B.T) (2/7) (by norm_num) (add_pos B.vp ht)
    (by linarith only [hh,B.uv])
  have h₃ := aux 4 (B.V+B.K+2*B.T) (2/7) (by norm_num)
    (by linarith only [ht,B.vp,B.kp]) (by linarith only [hh,B.uv,B.vk])
  have h₄ := aux 5 (B.A-B.T) (1/7) (by norm_num) (sub_pos.mpr B.ta)
    (by linarith only [ha,ht])
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄
  have h := B.basic
  simp only [div_eq_mul_inv] at h
  linarith only [h₁,h₂,h₃,h₄,h]

end Budget

end
end SPR.N8.Twin
