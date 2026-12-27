import SPR.N9.Clip667.Both

/-!
# Replacing the two upper exterior factors by one controlled pole
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def outside (t : ℝ) := gap t (M.pr M.z) + gap t (M.pr M.W) - gap t M.horizon
def offset := M.outside (M.pr M.m) - gap (M.pr M.m) M.pole

theorem pole_z : M.pole < M.pr M.z := by
  rw [pole,div_lt_iff₀ M.hor]
  exact mul_lt_mul_of_pos_left (M.under M.aW) (M.above M.gz)

theorem pole_W : M.pole < M.pr M.W := by
  rw [pole,div_lt_iff₀ M.hor,mul_comm (M.pr M.W)]
  exact mul_lt_mul_of_pos_right (M.under M.az) (M.above M.gW)

theorem pr_m : M.pr M.m < M.pole := by
  have ht := M.bulk_eq
  have hr : M.r₁ < M.bulk := M.ru₁.trans M.bulk_gt
  have he := mul_pos M.xp₁ (add_pos zero_lt_one (M.pu₁.trans M.bulk_gt))
  unfold r₁ at hr
  linarith only [ht,hr,he]

theorem pole_read {x : ℝ} (h : x < M.pole) :
    Positive ((M.pr M.z-x)*(M.pr M.W-x)/((M.horizon-x)*(M.pole-x)))
      (M.outside x - gap x M.pole) := by
  have hz := Positive.of_lt (h.trans M.pole_z)
  have hw := Positive.of_lt (h.trans M.pole_W)
  have hl := Positive.of_lt (h.trans (M.pole_z.trans (M.under M.az)))
  have hk := (hz.mul hw).div (hl.mul (Positive.of_lt h))
  refine ⟨hk.pos,?_⟩
  rw [hk.log,outside]
  ring

theorem pole_rise {t : ℝ} (hp : 0 < t) (ht : t < M.pr M.m) :
    M.outside t < gap t M.pole + M.offset := by
  have hi := M.pr_m
  have hh := hi.trans (M.pole_z.trans (M.under M.az))
  have he : M.pr M.z*M.pr M.W = M.horizon*M.pole :=
    (mul_div_cancel₀ _ M.hor.ne').symm
  have hu : 0 < M.horizon+M.pole-M.pr M.z-M.pr M.W := by
    apply lt_of_mul_lt_mul_left _ M.hor.le
    linarith only [he,mul_pos (sub_pos.mpr (M.under M.az)) (sub_pos.mpr (M.under M.aW))]
  have hf (x : ℝ) (hx : x < M.pole) : (M.pr M.z-x)*(M.pr M.W-x)/((M.horizon-x)*(M.pole-x)) =
      1+x*(M.horizon+M.pole-M.pr M.z-M.pr M.W)/((M.horizon-x)*(M.pole-x)) := by
    have hy := sub_pos.mpr (hx.trans (M.pole_z.trans (M.under M.az)))
    have hz := sub_pos.mpr hx
    field_simp
    linarith only [he]
  have h₁ := M.pole_read (ht.trans hi)
  have h₂ := M.pole_read hi
  rw [add_comm,← sub_lt_iff_lt_add,offset,← h₁.log,← h₂.log]
  apply Real.log_lt_log h₁.pos
  rw [hf t (ht.trans hi),hf _ hi]
  apply add_lt_add_right
  exact div_lt_div₀ (mul_lt_mul_of_pos_right ht hu)
    (mul_le_mul (sub_le_sub_left ht.le _) (sub_le_sub_left ht.le _)
      (sub_pos.mpr hi).le (sub_pos.mpr (ht.trans hh)).le)
    (by first | exact (mul_pos hp hu).le | exact (mul_pos (hp.trans ht) hu).le)
    (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hi))

end
end SPR.N9.LastSeven.Face
