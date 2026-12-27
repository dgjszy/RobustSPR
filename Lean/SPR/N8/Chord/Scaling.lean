import SPR.N8.Chord.HighLoss
import SPR.N8.Chord.HighEval

/-!
# Realizing the common variables of the two tables

The square roots come from ordered positive distances on the same chord.
The scale of p is greater than one by the actual lower endpoint price.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

def c₀ := Real.sqrt (1/P.L)
def w₀ := Real.sqrt (P.L/P.Y)
def u₀ := Real.sqrt (P.Y/P.H)
def v₀ := Real.sqrt (P.H/P.X)
def r₀ := Real.sqrt P.R
def m₀ := P.p*P.X*P.Y/P.R
def f₀ := Real.sqrt (P.X*P.Y/(P.q*P.H*P.L))

theorem c₂ : P.c₀ ^ 2 = 1 / P.L := Real.sq_sqrt (one_div_pos.mpr P.Lp).le
theorem w₂ : P.w₀ ^ 2 = P.L / P.Y := Real.sq_sqrt (div_pos P.Lp P.Yp).le
theorem u₂ : P.u₀ ^ 2 = P.Y / P.H := Real.sq_sqrt (div_pos P.Yp P.Hp).le
theorem v₂ : P.v₀ ^ 2 = P.H / P.X := Real.sq_sqrt (div_pos P.Hp P.Xp).le
theorem r₂ : P.r₀ ^ 2 = P.R := Real.sq_sqrt P.Rp.le
theorem f₂ : P.f₀ ^ 2 = P.X * P.Y / (P.q * P.H * P.L) :=
  Real.sq_sqrt (div_pos P.xy (mul_pos (mul_pos P.qp P.Hp) P.Lp)).le

theorem c₁ : 1 ≤ P.c₀ := Real.one_le_sqrt.mpr ((one_le_div P.Lp).mpr P.L1.le)
theorem w₁ : 1 ≤ P.w₀ := Real.one_le_sqrt.mpr ((one_le_div P.Yp).mpr P.YL.le)
theorem u₁ (hs : P.switched = true) : 1 ≤ P.u₀ :=
  Real.one_le_sqrt.mpr ((one_le_div P.Hp).mpr (P.HY hs).le)
theorem v₁ : 1 ≤ P.v₀ := Real.one_le_sqrt.mpr ((one_le_div P.Xp).mpr P.XH.le)
theorem r₁ : 1 ≤ P.r₀ := Real.one_le_sqrt.mpr P.R1
theorem m₁ : 1 ≤ P.m₀ := (one_le_div P.Rp).mpr P.RXY.le
theorem f₁ (hs : P.switched = true) : 1 ≤ P.f₀ :=
  Real.one_le_sqrt.mpr ((one_le_div (mul_pos (mul_pos P.qp P.Hp) P.Lp)).mpr (P.qHL hs).le)

theorem L_scale : 1 / P.c₀ ^ 2 = P.L := by rw [P.c₂,one_div_one_div]
theorem Y_scale : P.L / P.w₀ ^ 2 = P.Y := by
  rw [P.w₂,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ P.Lp.ne'
theorem H_scale : P.Y / P.u₀ ^ 2 = P.H := by
  rw [P.u₂,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ P.Yp.ne'
theorem X_scale : P.H / P.v₀ ^ 2 = P.X := by
  rw [P.v₂,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ P.Hp.ne'
theorem p_scale : P.m₀ * P.R / P.X / P.Y = P.p := by
  have hx := P.Xp
  have hy := P.Yp
  rw [m₀,div_mul_cancel₀ _ P.Rp.ne']
  field_simp

/-- The high branch is impossible at and above the transition. -/
theorem not_high (hs : P.switched = true) : P.ratio < 1 + P.delta := by
  by_contra! h
  obtain ⟨F⟩ := P.sheets
  have h₁ : 1 ≤ P.ratio := by linarith only [h,P.deltap]
  have ht := High.nonneg _ _ _ _ _ _ _ _ P.oneA.le P.w₁ P.c₁ (P.u₁ hs) P.v₁ P.r₁ P.m₁ h₁
  have hj : P.J/P.ratio/P.ratio = P.prod := by
    rw [← P.J_eq,mul_div_cancel_right₀ _ P.sp.ne',← P.mass_eq]
    exact mul_div_cancel_left₀ _ P.sp.ne'
  unfold High.test at ht
  dsimp only at ht
  rw [P.L_scale,P.Y_scale,P.H_scale,P.X_scale,P.r₂,P.p_scale,P.Ap_eq] at ht
  have ht' : 0 ≤ high P.A P.T P.H P.L P.X P.Y P.R (P.J/P.ratio/P.ratio) P.ratio := ht
  rw [hj] at ht'
  exact (P.high_lt F hs h).not_ge ht'

end
end SPR.N8.Back.Expanded
