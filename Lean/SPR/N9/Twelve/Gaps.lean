import SPR.N9.Twelve.High

/-!
# Twelve disjoint intervals with alternating endpoint values
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

def pin : Fin 13 → ℝ := ![D.α,D.τ,D.a,D.η,D.b,D.π,D.d,D.x,D.k,D.z,D.m,D.δ,D.n]

theorem pin_order : StrictMono D.pin := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact D.ατ
  · exact (D.τr.trans D.ra)
  · exact (D.aρ.trans D.ρη)
  · exact D.ηb
  · exact (D.bc.trans D.cπ)
  · exact (D.πi.trans D.id')
  · exact D.dx
  · exact (D.xβ.trans D.βk)
  · exact D.kz
  · exact D.zm
  · exact (D.mj.trans D.jδ)
  · exact D.δn

theorem continuous_comparison : Continuous D.comparison := by
  obtain ⟨p,_,_,_,hv⟩ := D.traced
  rw [← funext hv]
  exact p.continuous

namespace Live
variable {D} (h : D.Live)
include h

theorem root (i : Fin 12) :
    ∃ t, (D.pin i.castSucc < t ∧ t < D.pin i.succ) ∧ D.comparison t = 0 := by
  have hlt : D.pin i.castSucc < D.pin i.succ := D.pin_order Fin.castSucc_lt_succ
  have hp (h₁ : 0 < D.comparison (D.pin i.castSucc))
      (h₂ : D.comparison (D.pin i.succ) < 0) :=
    intermediate_value_Ioo' hlt.le D.continuous_comparison.continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h₂,h₁⟩)
  have hn (h₁ : D.comparison (D.pin i.castSucc) < 0)
      (h₂ : 0 < D.comparison (D.pin i.succ)) :=
    intermediate_value_Ioo hlt.le D.continuous_comparison.continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h₁,h₂⟩)
  fin_cases i
  · exact hp D.mark_α h.mark_τ
  · exact hn h.mark_τ D.mark_a
  · exact hp D.mark_a h.mark_η
  · exact hn h.mark_η D.mark_b
  · exact hp D.mark_b h.mark_π
  · exact hn h.mark_π h.mark_d
  · exact hp h.mark_d h.mark_x
  · exact hn h.mark_x D.mark_k
  · exact hp D.mark_k h.mark_z
  · exact hn h.mark_z h.mark_m
  · exact hp h.mark_m h.mark_δ
  · exact hn h.mark_δ D.mark_n

def atRoot (i : Fin 12) := Classical.choose (h.root i)
theorem below (i : Fin 12) : D.pin i.castSucc < h.atRoot i :=
  (Classical.choose_spec (h.root i)).1.1
theorem above (i : Fin 12) : h.atRoot i < D.pin i.succ :=
  (Classical.choose_spec (h.root i)).1.2
theorem at_zero (i : Fin 12) : D.comparison (h.atRoot i) = 0 :=
  (Classical.choose_spec (h.root i)).2

theorem increasing : StrictMono h.atRoot := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (h.above i.castSucc).trans (h.below i.succ)

end Live

end
end SPR.N9.Twelve.Frame
