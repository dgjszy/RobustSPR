import SPR.N8.Lane33.Build
import SPR.N8.Tables33.Far

/-!
# A strictly positive numerator on the edge chart
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene

variable (B : Scene)

def edgeInput := data .boundary (B.z + B.s - 1) (B.D - B.s) B.t B.u B.s

namespace Valid

variable {B} (H : B.Valid)

include H

theorem region : Region B.z B.D B.m :=
  ⟨H.zp, H.mp, H.m1, H.long, H.ds⟩

theorem edgeSmall (he : 1 ≤ B.z + B.s) :
    B.edgeInput.A₀ ≤ B.edgeInput.X * (B.edgeInput.z + B.edgeInput.L)
       - B.edgeInput.M * B.edgeInput.z := by
  let e := B.z + B.s - 1
  have ep : 0 ≤ e := sub_nonneg.mpr he
  have hp : 0 < 1 - 3 * B.s + B.s ^ 2 := by
    linarith only [H.s2, mul_le_mul_of_nonneg_left he H.sp.le]
  have h := mul_nonneg (show 0 ≤ 2 + e by positivity)
    (add_nonneg (mul_nonneg ep hp.le) (mul_nonneg (by linarith only [H.half] :
      0 ≤ 1 - 2 * B.s) (sq_nonneg e)))
  dsimp only [edgeInput, data, Input.L]
  unfold e at h
  linarith only [h]

theorem edgePositive (hz : B.z < 1) (he : 1 ≤ B.z + B.s) : 0 < B.edgeInput.A₀ := by
  let e := B.z + B.s - 1
  let d := B.D - B.s
  have ep : 0 ≤ e := sub_nonneg.mpr he
  have dp : 0 < d := sub_pos.mpr H.ds
  have sp := H.sp
  have tp := H.tp
  have h₀ := H.s1
  have hx : 0 < (1 + e + d) * (1 - B.s) * (2 + e) := by positivity
  have hh : 0 < (2 + e) * (1 - B.s) * (2 + 2 * e + d) - (1 + e - B.s) * (1 + B.s * e) := by
    have h₁ : 1 + e - B.s < 1 := by dsimp [e]; linarith
    have h₂ : 1 + B.s * e < 2 := by
      have h₃ : e < 1 := by dsimp [e]; linarith only [hz, H.half]
      linarith only [H.half, mul_lt_of_lt_one_right sp h₃]
    apply sub_pos.mpr
    refine lt_of_lt_of_le ((mul_lt_of_lt_one_left (by positivity) h₁).trans h₂) ?_
    have h₄ : (2 : ℝ) = 2 * (1 / 2) * 2 := by norm_num
    calc
      _ = 2 * (1 / 2) * 2 := h₄
      _ ≤ _ := by gcongr <;> linarith only [H.half, ep, dp]
  exact add_pos (mul_pos hx tp) (mul_pos dp hh)

theorem edgeBuild (hz : B.z < 1) (he : 1 ≤ B.z + B.s) : Ticket B B.edgeInput := by
  have h₀ : B.edgeInput.z = B.z := by dsimp only [edgeInput, data]; ring
  have h₁ : B.edgeInput.D = B.D := by dsimp only [edgeInput, data]; ring
  have hM : B.edgeInput.M = B.δ * (1 + B.s * (B.z + B.s - 1)) := by
    dsimp only [edgeInput, data, δ, n]
    ring
  have hX : B.edgeInput.X = B.C * ((B.n + B.s) * (1 - B.s)) := by
    dsimp only [edgeInput, data, C, n]
    ring
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg H.sp.le (sub_nonneg.mpr he))
  refine ⟨H, h₀, h₁, rfl, rfl, H.s1, ?_, hM.trans_gt (mul_pos H.δp hp),
    H.edgePositive hz he, H.edgeSmall he, ?_⟩
  · have h := H.sn
    unfold n at h
    dsimp only [edgeInput, data, E]
    linarith only [h]
  · rw [hX, hM, h₀]
    exact H.cost_le hp (by rw [H.smaller he, H.ratio])

end Valid
end Scene

end
end SPR.N8.Lane33
