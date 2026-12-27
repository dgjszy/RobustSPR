import SPR.N9.Pole667.Early

/-!
# Two inequalities in the normalized positions only
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem score_read {t b : ℝ} (ht : 0 < t) (hu : t < M.u₁) (hb : 0 < b) :
    Positive (t*(M.pole-1-t)/((t+M.a₁)*(t+b)*(M.u₁-t))) (M.score t b) := by
  have hp : 0 < M.pole-1-t := by
    linarith only [M.bulk_eq,M.bulk_gt,hu,mul_pos M.xp₁
      (add_pos zero_lt_one (M.pu₁.trans M.bulk_gt))]
  have hh := ((Positive.of_pos ht).mul (Positive.of_pos hp)).div
    (((Positive.of_pos (add_pos ht M.ap₁)).mul (Positive.of_pos (add_pos ht hb))).mul
      (Positive.of_pos (sub_pos.mpr hu)))
  refine ⟨hh.pos,?_⟩
  rw [hh.log,score]
  ring

theorem early_read :
    Positive (M.c₁*(M.pole-1+M.c₁+M.p₁+M.b₁)/
      ((M.a₁-M.c₁)*(M.u₁+M.c₁)*(M.p₁+M.c₁))) M.earlyScore := by
  have hl := M.wpole
  have hz : 0 < M.pole-1+M.c₁+M.p₁+M.b₁ := by
    unfold c₁
    linarith only [hl,M.xp₁,M.xpδ,M.bp₁]
  have hh := ((Positive.of_pos M.cp₁).mul (Positive.of_pos hz)).div
    (((Positive.of_pos (sub_pos.mpr M.ca₁)).mul (Positive.of_pos
      (add_pos M.pu₁ M.cp₁))).mul (Positive.of_pos (add_pos (M.xp₁.trans M.xpδ) M.cp₁)))
  refine ⟨hh.pos,?_⟩
  rw [hh.log,earlyScore]
  ring

theorem rp₁ : 0 < M.r₁ := M.xp₁.trans M.xr

theorem score_one :
    M.r₁*(M.pole-1-M.r₁)*((M.x₁+M.a₁)*(M.x₁+M.b₂)*(M.u₁-M.x₁)) <
    M.x₁*(M.pole-1-M.x₁)*((M.r₁+M.a₁)*(M.r₁+M.b₂)*(M.u₁-M.r₁)) := by
  have he := (M.score_read M.rp₁ M.ru₁ M.bp₂).lt
    (M.score_read M.xp₁ (M.xr.trans M.ru₁) M.bp₂) M.first_score
  exact (div_lt_div_iff₀ (mul_pos (mul_pos (add_pos M.rp₁ M.ap₁)
    (add_pos M.rp₁ M.bp₂)) (sub_pos.mpr M.ru₁))
    (mul_pos (mul_pos (add_pos M.xp₁ M.ap₁) (add_pos M.xp₁ M.bp₂))
      (sub_pos.mpr (M.xr.trans M.ru₁)))).mp he

theorem score_two (h : M.b₂ < M.a₁) :
    M.r₁*(M.pole-1-M.r₁)*((M.a₁-M.c₁)*(M.u₁+M.c₁)*(M.p₁+M.c₁)) <
    M.c₁*(M.pole-1+M.c₁+M.p₁+M.b₂)*((M.r₁+M.a₁)*(M.r₁+M.b₂)*(M.u₁-M.r₁)) := by
  have hh : M.b₁ < M.a₁ := by simpa [b₂] using h
  rw [b₂,min_eq_right hh.le]
  exact (div_lt_div_iff₀ (mul_pos (mul_pos (add_pos M.rp₁ M.ap₁)
    (add_pos M.rp₁ M.bp₁)) (sub_pos.mpr M.ru₁))
    (mul_pos (mul_pos (sub_pos.mpr M.ca₁) (add_pos M.pu₁ M.cp₁))
      (add_pos (M.xp₁.trans M.xpδ) M.cp₁))).mp
    ((M.score_read M.rp₁ M.ru₁ M.bp₁).lt M.early_read M.second_score)

end
end SPR.N9.LastSeven.Face
