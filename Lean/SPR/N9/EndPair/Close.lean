import SPR.N9.EndPair.Impossible
import SPR.N9.Gateway.Close

/-!
# Removing the spanning witness after the physical limiting selection
-/
namespace SPR.N9.EndPair
noncomputable section

theorem reject : ¬ Limit.Witness word := by
  intro hw
  obtain ⟨M⟩ := hw.2 (by decide)
  exact Chart.impossible ⟨.old,M,by simp,by simp⟩

/-- Limit selection can change the physical pattern. This list labels witnesses
in the exact limit criterion, without ruling out a realization in isolation. -/
def remaining := Gateway.exclusion.remaining.filter (fun d => decide (d ≠ word))

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Limit.Witness d := by
  rw [Limit.criterion Gateway.exclusion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hw⟩
    rintro rfl
    exact reject hw
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

set_option maxHeartbeats 36000000 in
-- The original list is recomputed inside the kernel.
theorem count : remaining.length = 13 := by decide +kernel

end
end SPR.N9.EndPair
