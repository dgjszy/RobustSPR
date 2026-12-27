import SPR.N9.End667.Even

/-!
# Three-factor comparisons in projective coordinates
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

structure Positive (x u : ℝ) : Prop where
  pos : 0 < x
  log : Real.log x = u

namespace Positive

variable {x y u v : ℝ}

theorem of_lt (h : x < y) : Positive (y-x) (gap x y) := ⟨sub_pos.mpr h,rfl⟩
theorem of_pos (h : 0 < x) : Positive x (Real.log x) := ⟨h,rfl⟩

theorem mul (h : Positive x u) (k : Positive y v) : Positive (x*y) (u+v) :=
  ⟨mul_pos h.pos k.pos,by rw [Real.log_mul h.pos.ne' k.pos.ne',h.log,k.log]⟩

theorem div (h : Positive x u) (k : Positive y v) : Positive (x/y) (u-v) :=
  ⟨div_pos h.pos k.pos,by rw [Real.log_div h.pos.ne' k.pos.ne',h.log,k.log]⟩

theorem lt (h : Positive x u) (k : Positive y v) (he : u < v) : x < y := by
  rw [← h.log,← k.log] at he
  exact (Real.log_lt_log_iff h.pos k.pos).mp he

theorem le (h : Positive x u) (k : Positive y v) (he : u ≤ v) : x ≤ y :=
  le_of_not_gt fun hy ↦ he.not_gt (by rw [← h.log,← k.log]; exact Real.log_lt_log k.pos hy)

end Positive

theorem pr_even :
    (M.pr M.δ-M.pr M.i)*(M.pr M.δ-M.pr M.k)*(M.pr M.n-M.pr M.δ) ≤
    (M.pr M.γ-M.pr M.i)*(M.pr M.γ-M.pr M.k)*(M.pr M.n-M.pr M.γ) := by
  have hi := M.ig.trans M.gγ
  exact (((Positive.of_lt (M.rising M.ai (hi.trans M.γδ))).mul
    (Positive.of_lt (M.rising M.ak (M.kγ.trans M.γδ)))).mul
    (Positive.of_lt (M.rising M.aδ M.δn))).le
    (((Positive.of_lt (M.rising M.ai hi)).mul (Positive.of_lt (M.rising M.ak M.kγ))).mul
      (Positive.of_lt (M.rising M.aγ (M.γδ.trans M.δn)))) M.even_log

theorem pr_gain :
    (0-M.pr M.d)*(M.pr M.h-M.pr M.i)*(M.pr M.l-1) <
    (M.pr M.d-M.pr M.i)*(M.pr M.l-0)*(1-M.pr M.h) := by
  rw [← M.pr_g,← M.pr_j,M.pr_gap M.ad M.ag,M.pr_gap M.ai M.ah,M.pr_gap M.aj M.al,
    M.pr_gap M.ai M.ad,M.pr_gap M.ag M.al,M.pr_gap M.ah M.aj]
  have ha := sub_pos.mpr M.ad
  have hb := sub_pos.mpr M.ag
  have hc := sub_pos.mpr M.ai
  have hd := sub_pos.mpr M.ah
  have he := sub_pos.mpr M.aj
  have hf := sub_pos.mpr M.al
  have hg := M.beam_pos
  field_simp
  exact M.low_gain

end
end SPR.N9.LastSeven.Face
