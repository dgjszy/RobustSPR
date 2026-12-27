import SPR.N9.Bend.Shape
import SPR.N9.Bend.Factor

/-!
# The exact four-cut square lies above the second tangent by more than a square
-/

namespace SPR.N9.Bend

noncomputable section



namespace Shape

variable (P : Shape)


theorem back_A : P.W P.y * (1 + (P.a₁ - P.w₁) * P.y + P.y ^ 2) < P.A P.y := by
  have h₀ : 1 * (1 + 2 * P.y + P.y ^ 2) ≤ (1 + P.y) ^ 2 := by apply le_of_eq; ring
  have h₁ := carry h₀ P.yp one_pos (by linarith only [P.DV,P.V1] : P.D < 2)
    P.DV P.vpos.le
  have hd := Beam.line_pos P.yp P.dpos.le
  have hj := Beam.line_pos P.yp P.jpos.le
  have hz := Beam.line_pos P.yp P.Zp.le
  rw [one_mul] at h₁
  have h₂ := carry h₁.le P.yp hd
    (by linarith only [P.DV,P.JH,P.HD,P.V1] : P.J < 2 + P.V - P.D)
    (P.JH.trans (P.HD.trans P.DV)) P.vpos.le
  have h₃ := carry h₂.le P.yp (mul_pos hd hj)
    (by linarith only [P.DV,P.JH,P.HD,P.V1,P.ZL,P.LJ] :
      P.Z < 2 + P.V - P.D + P.V - P.J) P.ZQ P.qpos.le
  let a := 2 + P.V - P.D + P.V - P.J + P.Q - P.Z
  have ha : 0 < a := by unfold a; linarith only [P.DV,P.HD,P.JH,P.ZQ]
  have hp : 0 < P.Y P.y := mul_pos (mul_pos hd hj) hz
  have h₄ := add_line h₃ P.yp hp ha P.qpos.le
  have h₅ := add_line h₄ P.yp hp (add_pos ha P.qpos) P.mpos.le
  have h₆ := add_line h₅ P.yp hp (add_pos (add_pos ha P.qpos) P.mpos) P.mpos.le
  have ht := past h₆ P.yp hp (add_pos (add_pos (add_pos ha P.qpos) P.mpos) P.mpos)
    P.np.le P.τh ((mul_le_mul_of_nonneg_right P.τh P.yp.le).trans_lt P.ny1)
  rw [show P.a₁ - P.w₁ = a + P.Q + P.M + P.M + P.n - P.τ by unfold a₁ w₁ a; ring]
  unfold A W
  convert! ht using 1
  ring

end Shape

end
end SPR.N9.Bend

