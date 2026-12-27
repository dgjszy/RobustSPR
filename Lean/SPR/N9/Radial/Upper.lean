import SPR.N9.Radial.Fixed

/-!
# Trade the remote pole against the growing gain
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

def expense₁ (F : ℝ) :=
  P.q^2 * (1 + drift P * (F-P.g^2) * (1 - Desk.z P)) -
    Desk.e P * Desk.t P - P.q^2 * (drift P * t P / 2) * Desk.t P

theorem drift_pos : 0 < drift P :=
  div_pos P.dp (mul_pos P.Vp (sq_pos_of_pos (Desk.gp P)))

theorem tilt (F : ℝ) :
    Desk.upper P F = 1 + drift P * (F-P.g^2) := by
  have hg := Desk.gp P
  have hv := P.Vp
  have hh : P.q-P.g = P.V-P.d := by unfold Frame.V Frame.d; ring
  rw [Desk.upper,hh,drift]
  field_simp
  ring

theorem excess (hf : Table.floor P ≤ Desk.area P) :
    1 ≤ Desk.upper P (Desk.area P) := by
  have h₀ : P.g^2 ≤ P.g^3 / P.d := by
    rw [le_div_iff₀ P.dp]
    have hi := P.low.trans P.αi
    unfold Frame.d
    linarith only [mul_pos (sq_pos_of_pos (Desk.gp P)) hi]
  rw [tilt]
  exact le_add_of_nonneg_right (mul_nonneg (drift_pos P).le
    (sub_nonneg.mpr (h₀.trans ((le_max_left _ _).trans hf))))

theorem remote :
    drift P * t P / 2 ≤ Desk.upper P (Desk.area P) * (1 / (2 * P.B)) := by
  have h₁ := Desk.ap P
  have h₂ := Desk.bp P
  have h₃ := P.Bp
  have h₄ := Desk.gp P
  have h₅ := P.Vp
  have h₆ := (drift_pos P).le
  have ht : t P ≤ Desk.a P := by unfold t Desk.a; linarith only [P.pN]
  have he : t P * P.B ≤ Desk.area P := by
    unfold Desk.area
    apply mul_le_mul ht _ h₃.le h₁.le
    unfold Frame.B
    linarith only [P.gp,P.lt]
  have hs : 0 ≤ (P.q-P.g) / P.V := div_nonneg h₂.le h₅.le
  have hx := (mul_le_mul_of_nonneg_left he h₆).trans (le_add_of_nonneg_right hs)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<2*P.B)]
  rw [Desk.upper,add_div]
  rw [show P.d * Desk.area P / P.g^2 / P.V = drift P * Desk.area P by
    rw [drift]
    field_simp]
  linarith only [hx]

end Lane

end
end SPR.N9.Radial
