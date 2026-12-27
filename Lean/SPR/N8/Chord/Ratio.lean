import SPR.N8.Chord.Price

/-!
# Scales when the fifth contact changes corner

The ratio uses the square root of the constant coefficient of Q.
This differs from the scale σ used for the same-corner argument.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

def massRoot := P.Y*P.ell
def ratio := P.massRoot/P.prod
def dual := P.invA/P.ratio
def J := P.H*P.L*P.R/(P.A*P.p^2*P.X^2)

theorem massp : 0 < P.massRoot := mul_pos P.Yp P.ell_pos
theorem sp : 0 < P.ratio := div_pos P.massp P.prod_pos
theorem dualp : 0 < P.dual := div_pos P.lp P.sp
theorem dual_eq : P.dual * P.ratio = P.invA := div_mul_cancel₀ _ P.sp.ne'
theorem mass_eq : P.ratio * P.prod = P.massRoot := div_mul_cancel₀ _ P.prod_pos.ne'
theorem mass_sq : P.massRoot ^ 2 * (P.p * P.X) ^ 2 = P.q * P.H * P.L * P.R := by
  obtain ⟨F⟩ := P.sheets
  have h := F.mass
  rw [← P.Ap_eq,P.ell_mass F] at h
  apply mul_left_cancel₀ (sq_pos_of_pos P.Ap).ne'
  unfold massRoot
  linear_combination h

theorem J_eq : P.massRoot * P.ratio = P.J := by
  have hp := P.pp
  have ha := P.Ap
  have hx := P.Xp
  have hq := P.qp
  rw [ratio,P.prod_eq,J]
  field_simp
  linarith only [P.mass_sq]

theorem J_small : P.A * P.J < P.R := by
  rw [J,← mul_div_assoc,div_lt_iff₀
    (mul_pos (mul_pos P.Ap (sq_pos_of_pos P.pp)) (sq_pos_of_pos P.Xp))]
  have h := (mul_lt_of_lt_one_right P.Hp P.L1).trans (P.HL.trans P.L1)
  have hb := h.trans (one_lt_pow₀ P.pX (by decide : (2:ℕ) ≠ 0))
  linarith only [mul_lt_mul_of_pos_left hb (mul_pos P.Ap P.Rp)]

theorem qHL (hs : P.switched = true) : P.q * P.H * P.L < P.X * P.Y := by
  have hp := P.paired_bound
  rw [Layout.anchor,hs,if_pos rfl] at hp
  apply lt_of_mul_lt_mul_right _ P.Gp.le
  exact hp.trans ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left P.KG P.Xp)
    P.Yp).trans_eq (by ring))

theorem W_sq : P.W ^ 2 = P.q * P.H * P.L / P.R := by
  rw [W,mul_pow,P.θq,P.mean_sq]
  ring

theorem WXY (hs : P.switched = true) : P.W ^ 2 < P.X * P.Y := by
  rw [P.W_sq,div_lt_iff₀ P.Rp]
  exact (P.qHL hs).trans_le (le_mul_of_one_le_right P.xy.le P.R1)

theorem WY (hs : P.switched = true) : P.W < P.Y := by
  apply lt_of_pow_lt_pow_left₀ 2 P.Yp.le
  rw [pow_two P.Y]
  exact (P.WXY hs).trans (mul_lt_mul_of_pos_right (P.XK.trans P.KY) P.Yp)

theorem ellY (hs : P.switched = true) : P.ell < P.Y := P.ell_W.trans (P.WY hs)

end
end SPR.N8.Back.Expanded
