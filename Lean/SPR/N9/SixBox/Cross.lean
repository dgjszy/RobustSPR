import SPR.N9.SixBox.Measure

/-!
# Use the second derivative constraint without dividing by any estimated gap
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Point
variable (P : Point)

theorem bd' : P.b * P.D < 1 := (mul_comm _ _).trans_lt P.bD
theorem bb' : P.b * P.B < 1 := (mul_comm _ _).trans_lt P.bB
theorem bt' : P.b * P.T < 1 := (mul_lt_mul_of_pos_left P.tb P.ap).trans P.bb'

def refund := P.Z / (1 - P.b * P.D)

theorem y_refund : P.D * P.refund ≤ P.Y := by
  have hp := sub_pos.mpr P.bD
  rw [P.y_id,refund,mul_comm P.b P.D,← mul_div_assoc]
  exact (div_le_div_of_nonneg_right
    ((mul_lt_mul_of_pos_left P.zs P.dp).le.trans_eq (mul_comm _ _)) hp.le).trans
    (le_add_of_nonneg_right (div_pos (mul_pos (sub_pos.mpr P.a1) P.kp)
      (sub_pos.mpr P.bB)).le)

def budget := P.D * P.r * P.b * (2 * (P.b - P.η) + P.Z)
theorem budget_pos : 0 < P.budget :=
  mul_pos (mul_pos (mul_pos P.dp P.rp) P.ap)
    (add_pos (mul_pos zero_lt_two (sub_pos.mpr P.eb)) P.zp)

theorem cross (w : P.Tests) :
    P.H * (1 + P.e) * (1 - P.b * P.B) * (1 - P.b * P.T) *
      (P.b - P.η) * (P.b - P.η) / P.budget ≤ P.refund := by
  have h := w.tangent
  have := P.hp
  have := sub_pos.mpr P.eb
  rw [refund,div_le_div_iff₀ P.budget_pos (sub_pos.mpr P.bd'),budget]
  field_simp at h
  linarith only [h]
end Point

end
end SPR.N9.SixBox
