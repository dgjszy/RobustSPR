import SPR.N9.LowWindow.Physical

/-!
# Products in the normalized chart

These identities use only ordered roots. In particular the factor b
allows all expressions with K in the denominator to stay bounded.
-/

noncomputable section
namespace SPR.N9.LowWindow.Chart
variable (v : LowWindow.Chart)

theorem Re : v.R < v.e := v.Rη.trans v.ηe
theorem KL : 1 < v.K := v.oneL.trans v.LK
theorem hl : 1 < v.h := v.oneL.trans v.Lh
theorem kl : 1 < v.k := v.hl.trans v.hk
theorem kp : 0 < v.k := v.hp.trans v.hk
theorem sx : v.s * v.x < 1 := sub_pos.mp v.Vp
theorem cx : v.c * v.x < 1 := (mul_lt_mul_of_pos_right v.cs v.xp).trans v.sx
theorem ex : v.e * v.x < 1 := sub_pos.mp v.dp
theorem Rx : v.R * v.x < 1 := (mul_lt_mul_of_pos_right v.Rc v.xp).trans v.cx
theorem Sp : 0 ≤ v.S := le_max_left _ _
theorem Su : v.S ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg v.Dp.le
    (mul_pos (sub_pos.mpr (v.su.trans v.oneL)) (sub_pos.mpr v.oneL)).le))
theorem Lx : v.L * v.x = 1 := mul_one_div_cancel v.Lp.ne'
theorem hx : v.h * v.x = 1 + v.y := by
  unfold y H x
  have hp := v.Lp
  field_simp
  ring
theorem Hx : v.H * v.x = v.y := mul_one_div _ _
theorem Kx : v.K * v.x = 1 + v.n := by
  unfold n x
  have hp := v.Lp
  field_simp
  ring
theorem Nx : v.N * v.x = 1 + v.n - v.x * (v.P + v.R) := by
  rw [← v.Kx,N]
  ring
theorem xb : v.x * v.b = 1 / v.K := by
  rw [x,b,div_mul_div_comm,one_mul]
  have hl := v.Lp
  have hk := v.Kp
  field_simp

theorem xbu : v.x * v.b < 1 := by rw [v.xb]; exact (div_lt_one v.Kp).mpr v.KL
theorem bn : (1 + v.n) * v.b = 1 := by
  rw [← v.Kx,mul_assoc,v.xb,mul_one_div_cancel v.Kp.ne']

theorem lower_b {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h : a * v.n ≤ d) :
    a / (a + d) ≤ v.b := by
  rcases ha.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_div]
    exact v.bp.le
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg h₀ hd)]
  calc
    a = v.b * (a + a * v.n) := by linear_combination -a * v.bn
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl h) v.bp.le

theorem Dx : v.D * v.x^2 = v.y * v.n := by
  rw [D,← v.Hx,n,x]
  ring

theorem Cx : v.C * v.x^2 = v.y * (1 + v.y - v.I * v.x) := by
  rw [← v.hx,C,← v.Hx]
  ring

theorem ident : v.c = v.R + (v.P - v.R) * v.U := by
  rw [U,mul_div_cancel₀ _ (sub_pos.mpr v.RP).ne']
  ring

theorem low : v.s = v.e + (1 - v.e) * v.t := by
  rw [t,mul_div_cancel₀ _ (sub_pos.mpr v.eu).ne']
  ring

theorem gt : (1 - v.W) * v.G = 1 - v.t := by
  have h₁ := sub_pos.mpr v.cu
  have h₂ := sub_pos.mpr v.ru
  have h₃ := sub_pos.mpr v.eu
  rw [G,W,t]
  field_simp
  ring

end SPR.N9.LowWindow.Chart
end
