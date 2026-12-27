import SPR.N8.Chord44.Double
import SPR.N8.Chord44.Slopes

/-!
# Positive scales of the residual

These coordinates are shared by the two cases. The estimate for σ at
the end uses the additional order Y < H in the same-corner case.
-/

namespace SPR.N8.Chord44.Expanded

noncomputable section

variable (P : Expanded)

/-- Square root of the contact product divided by the chord ratio. -/
def θ := Real.sqrt (P.q/P.R)
def mean := Real.sqrt (P.H*P.L)
def W := P.θ*P.mean
def σ := P.θ*(P.X*P.Y)/P.mean
def D := P.R/(P.X*P.Y)
def ell := P.D*P.W/P.p

theorem θp : 0 < P.θ := Real.sqrt_pos.mpr (div_pos P.qp P.Rp)
theorem θq : P.θ ^ 2 = P.q / P.R := Real.sq_sqrt (div_pos P.qp P.Rp).le
theorem θR : P.θ ^ 2 * P.R = P.q := by rw [P.θq,div_mul_cancel₀ _ P.Rp.ne']
theorem θq_le : P.θ ^ 2 ≤ P.q := by
  simpa only [P.θR] using (le_mul_of_one_le_right (sq_nonneg P.θ) P.R1)

theorem θ1 : P.θ ≤ 1 := by nlinarith only [P.θq_le,P.q1]
theorem xy : 0 < P.X * P.Y := mul_pos P.Xp P.Yp
theorem mp : 0 < P.mean := Real.sqrt_pos.mpr (mul_pos P.Hp P.Lp)
theorem mean_sq : P.mean ^ 2 = P.H * P.L := Real.sq_sqrt (mul_pos P.Hp P.Lp).le

theorem m1 : P.mean < 1 := by
  have h := (mul_lt_of_lt_one_right P.Hp P.L1).trans (P.HL.trans P.L1)
  nlinarith only [P.mean_sq,h]

theorem Wp : 0 < P.W := mul_pos P.θp P.mp
theorem Wθ : P.W < P.θ := mul_lt_of_lt_one_right P.θp P.m1
theorem W1 : P.W < 1 := P.Wθ.trans_le P.θ1
theorem σp : 0 < P.σ := div_pos (mul_pos P.θp P.xy) P.mp
theorem Dp : 0 < P.D := div_pos P.Rp P.xy
theorem Dxy : P.D * (P.X * P.Y) = P.R := div_mul_cancel₀ _ P.xy.ne'
theorem D1 : 1 < P.D := (one_lt_div P.xy).mpr
  (((mul_lt_of_lt_one_right P.Xp P.Y1).trans P.X1).trans_le P.R1)

theorem D_lt : P.D < P.p := by
  rw [D,div_lt_iff₀ P.xy,← mul_assoc]
  exact P.RXY

theorem ell_pos : 0 < P.ell := div_pos (mul_pos P.Dp P.Wp) P.pp

theorem ell_W : P.ell < P.W := by
  rw [ell,div_lt_iff₀ P.pp,mul_comm P.W]
  exact mul_lt_mul_of_pos_right P.D_lt P.Wp

theorem ell₁ : P.ell < 1 := P.ell_W.trans P.W1

theorem ell_sq : P.ell ^ 2 < P.prod := by
  rw [P.prod_eq]
  calc
    _ < P.W^2 := pow_lt_pow_left₀ P.ell_W P.ell_pos.le (by decide)
    _ ≤ P.q := (pow_le_pow_left₀ P.Wp.le P.Wθ.le 2).trans P.θq_le
    _ ≤ _ := le_mul_of_one_le_left P.qp.le P.oneA

theorem scale_prod : P.σ * (P.T * P.ell) = P.prod := by
  have hm := P.mp
  have hx := P.Xp
  have hy := P.Yp
  have hp := P.pp
  rw [P.prod_eq,← P.θR,← P.Ap_eq,σ,ell,D,W]
  field_simp

theorem ell_mass (F : P.Sheets) : F.Q.e = P.Y ^ 2 * P.ell ^ 2 := by
  have hm := P.mp
  have hx := P.Xp
  have hy := P.Yp
  have hp := P.pp
  apply mul_left_cancel₀ (sq_pos_of_pos (mul_pos P.Tp hx)).ne'
  rw [F.mass,← P.θR,← P.Ap_eq,ell,D,W]
  field_simp
  rw [P.mean_sq]
  ring

theorem σX (h : P.switched = false) : P.σ ≤ P.θ * P.X := by
  have hm : P.Y ≤ P.mean := by
    apply le_of_sq_le_sq _ P.mp.le
    rw [P.mean_sq,pow_two]
    exact mul_le_mul (P.YH h).le P.YL.le P.Yp.le P.Hp.le
  rw [σ,div_le_iff₀ P.mp,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (mul_pos P.θp P.Xp).le

end
end SPR.N8.Chord44.Expanded
