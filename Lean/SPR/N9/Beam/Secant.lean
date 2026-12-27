import SPR.N9.Beam.Shift

/-!
# One secant controls both the constant and the end value
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


def F := val P.O P.D P.H P.K 1
def T := val P.O P.D P.H P.K P.U
def J := ((1 - P.C) * P.F - (P.U - P.C) * P.T) / (1 - P.U)

theorem fv : (1 - P.H) * (1 - P.K) * P.F = P.ω * (1 - P.D) := by
  simp only [F,val,ω,mul_one]
  have h₁ := sub_pos.mpr P.H1
  have h₂ := sub_pos.mpr P.K1
  field_simp

theorem Fp : 0 < P.F := by
  rw [F,val,mul_one,mul_one,mul_one,mul_one]
  exact div_pos (mul_pos P.ωp (sub_pos.mpr P.D1))
    (mul_pos (sub_pos.mpr P.H1) (sub_pos.mpr P.K1))

theorem Up : 0 < P.U := P.Sp.trans P.SU

theorem left_pos {x : ℝ} (hx : x < 1) : 0 < 1 - P.U * x :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.Up hx).trans P.U1)

theorem right_pos {x : ℝ} (hx : x < 1) : 0 < 1 - x * P.U := by
  rw [mul_comm x]
  exact P.left_pos hx

theorem tv : (1 - P.H * P.U) * (1 - P.K * P.U) * P.T = (1 - P.O * P.U) * (1 - P.D * P.U) :=
  normal_val (P.right_pos P.H1) (P.right_pos P.K1)

theorem jv : (1 - P.U) * P.J = (1 - P.C) * P.F - (P.U - P.C) * P.T :=
  mul_div_cancel₀ _ (sub_pos.mpr P.U1).ne'

theorem χp : P.H * P.K * P.J < P.O * P.D := by
  have hf : (1 - P.H) * (1 - P.K) * P.F = (1 - P.O) * (1 - P.D) := P.fv
  have he := secant_eq hf P.tv
    (normal_pivot P.Hp P.H1 (P.left_pos P.H1))
    (normal_pivot P.Kp P.K1 (P.left_pos P.K1)) P.jv
  have hp := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr P.H1)
    (sub_pos.mpr P.K1)) (P.right_pos P.H1)) (P.right_pos P.K1)) (sub_pos.mpr P.U1)
  have hj := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')
  exact sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos (mul_pos P.Hp P.Kp) (sub_pos.mpr P.raised)).trans_eq hj) (sub_pos.mpr P.HK).le)

theorem FT : P.F < P.T := by
  have hf : (1 - P.H) * (1 - P.K) * P.F = (1 - P.O) * (1 - P.D) := P.fv
  have he := value_eq hf P.tv P.jv
  have hp := mul_pos (mul_pos (sub_pos.mpr P.OH) (sub_pos.mpr (P.HK.trans P.KD)))
    (sub_pos.mpr P.U1)
  have h₁ := pos_of_mul_pos_right (hp.trans_eq he)
    (mul_pos (sub_pos.mpr P.H1) (P.right_pos P.H1)).le
  have h₂ := (mul_pos (sub_pos.mpr P.U1) (sub_pos.mpr P.χp)).trans (sub_pos.mp h₁)
  apply sub_pos.mp
  exact pos_of_mul_pos_right h₂ (mul_pos P.Hp
    (sub_pos.mpr ((mul_lt_of_lt_one_right P.Kp (P.CS.trans P.S1)).trans P.K1))).le

theorem JF : P.J < P.F := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr P.U1).le
  linarith only [P.jv,mul_pos (sub_pos.mpr (P.CS.trans P.SU)) (sub_pos.mpr P.FT)]

end View

end
end SPR.N9.Beam

