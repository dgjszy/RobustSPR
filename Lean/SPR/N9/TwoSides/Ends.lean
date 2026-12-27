import SPR.N9.TwoSides.Curve
import SPR.N9.TwoSides.Interior

/-!
# Two different charges from one observed fall

The first bound uses the distance from η to the second contact, the other
uses the distance from η to the first. They hold at the closed ends.
-/
namespace SPR.N9.Twelve.Frame.Live
noncomputable section
open SPR.N8

variable {D : Frame} (h : D.Live)
include h

private theorem sample {o t : ℝ} (ho : o < D.a) (ha : D.a < t) (hb : t < D.b) :
    TwoSides.defect D.a D.b t ((D.a - D.η) * D.payAt o D.a)
      ((D.b - D.η) * D.payAt o D.b) (D.reading o t) =
      (D.b - D.a) * (t - D.a) * (D.b - t) * D.roomAt o t := by
  rw [← h.paid_eq D.athe D.ab'.le D.aρ.ne (by simp [P]),
    ← h.paid_eq (D.athe.trans D.ab') le_rfl (D.ρη.trans D.ηb).ne' (by simp [P])]
  exact D.curve ho ha hb

theorem left_half {o t : ℝ} (hp : 0 ≤ o) (ho : o < D.a) (ha : D.a ≤ t) (he : t ≤ D.η) :
    (D.b - D.η) * (D.payAt o D.a - D.payAt o D.b) ≤
      (D.b - D.a) * (D.b - t) * D.roomAt o t := by
  have h₁ := D.aρ.trans D.ρη
  have hu : Set.Icc D.a D.η ⊆ Set.Icc D.a D.b := Set.Icc_subset_Icc le_rfl D.ηb.le
  refine TwoSides.closed (f := fun u => (D.b - D.a) * (D.b - u) * D.roomAt o u)
    h₁ ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      ((D.room_continuous ho).mono hu)) ?_ ⟨ha,he⟩
  intro u hl hr
  have hb := hr.trans D.ηb
  exact TwoSides.left hl hr.le D.ηb
    ((mul_le_mul_of_nonpos_left (D.price_falls hp ho hl hb.le).le (sub_nonpos.mpr hr.le)).trans
      (h.paid_at hp (ho.trans hl) hb.le)) (h.sample ho hl hb)

theorem right_half {o t : ℝ} (hp : 0 ≤ o) (ho : o < D.a) (he : D.η ≤ t) (hb : t ≤ D.b) :
    (D.η - D.a) * (D.payAt o D.a - D.payAt o D.b) ≤
      (D.b - D.a) * (t - D.a) * D.roomAt o t := by
  have h₁ := D.aρ.trans D.ρη
  have hu : Set.Icc D.η D.b ⊆ Set.Icc D.a D.b := Set.Icc_subset_Icc h₁.le le_rfl
  refine TwoSides.closed (f := fun u => (D.b - D.a) * (u - D.a) * D.roomAt o u)
    D.ηb ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
      ((D.room_continuous ho).mono hu)) ?_ ⟨he,hb⟩
  intro u hl hr
  have ha := h₁.trans hl
  exact TwoSides.right h₁ hl.le hr
    ((mul_le_mul_of_nonneg_left (D.price_falls hp (ho.trans ha) hr le_rfl).le
      (sub_nonneg.mpr hl.le)).trans (h.paid_at hp (ho.trans ha) hr.le)) (h.sample ho ha hr)

end
end SPR.N9.Twelve.Frame.Live
