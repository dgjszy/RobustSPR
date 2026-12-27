import SPR.N9.Bend.Shape

/-!
# The alternating high roots improve the backward comparison for both widths
-/

namespace SPR.N9.Bend

noncomputable section



namespace Shape

variable (P : Shape)


open Beam (line line_pos under)

theorem back_root :
    (1 + P.s * P.y) * P.B P.y ≤ P.Y P.y * (1 + P.g * P.y) := by
  have hd := line_pos P.yp P.dpos.le
  have hj := line_pos P.yp P.jpos.le
  have h₁ : line P.y P.s * line P.y P.H ≤
      line P.y P.D * line P.y (P.s + P.H - P.D) := by
    rw [← sub_nonpos, Beam.line_id]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((P.DV.trans P.V1).trans P.s1).le) (sub_nonpos.mpr P.HD.le))
      (sq_nonneg _)
  have h₂ : line P.y P.s * line P.y P.H * line P.y P.L ≤
      line P.y P.D * line P.y P.J * line P.y (P.s + P.H - P.D + P.L - P.J) := by
    refine (mul_le_mul_of_nonneg_right h₁ (line_pos P.yp P.lpos.le).le).trans ?_
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [← sub_nonpos,Beam.line_id]
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [P.s1,P.V1,P.DV,P.JH]) (sub_nonpos.mpr P.LJ.le)
  have h₃ : line P.y (P.s + P.H - P.D + P.L - P.J) ≤ line P.y P.Z * line P.y P.g := by
    have he : P.s + P.H - P.D + P.L - P.J = P.g + P.Z := by unfold g δ; ring
    rw [he]
    unfold line
    linarith only [mul_pos (mul_pos P.Zp P.gp) (pow_pos P.yp 2)]
  rw [B,Y,← mul_assoc, mul_assoc _ (1 + P.Z * P.y)]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ (mul_pos hd hj).le)

theorem back_F (i : ℕ) (hi : i ≤ 4) :
    P.F i P.y ≤ P.W P.y * (1 + (P.f₁ i - P.w₁) * P.y) := by
  have hu := odd_back P.np P.yp P.ny (by linarith only [P.nh,P.s1,P.cs] : 2 * P.n ≤ P.c) i hi
  rw [F,mul_assoc,f₁,show P.w₁ + P.c - i * P.n - P.w₁ = P.c - i * P.n by ring]
  exact mul_le_mul_of_nonneg_left hu P.Wp.le

theorem back_product :
    0 < (1 - P.p * P.y) * (1 + P.s * P.y) * P.B P.y :=
  mul_pos (mul_pos (sub_pos.mpr P.py) (line_pos P.yp P.sp.le))
    (mul_pos (line_pos P.yp P.hpos.le) (line_pos P.yp P.lpos.le))

end Shape

end
end SPR.N9.Bend

