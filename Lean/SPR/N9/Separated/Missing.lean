import SPR.N9.Separated.Positive
import SPR.N9.Separated.Mirror

/-!
# The six necessary positions in the separated regime

Either reading can supply the low quartic. In the reversed reading
the powers 0, 1, 4 become 9, 8, 5 in the original template.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

/-- The same six powers as in the explicit variable-leading example. -/
def core : Finset (Fin 10) := {0,1,4,5,8,9}

def support (K : RawBox 9) : Finset (Fin 10) :=
  Finset.univ.filter (fun i ↦ K.lower i < K.upper i)

@[simp] theorem mem_support (i : Fin 10) : i ∈ support K ↔ K.lower i < K.upper i := by
  simp [support]

theorem support_eq (K : RawBox 9) {h : ℝ} (hh : 0 < h) :
    support (family K hh) = support K := by
  ext i
  rw [mem_support, mem_support, moving]

theorem forced (h₁ : Active (low K)) (h₂ : Active (low K.flip)) :
    core ⊆ support K := by
  intro i hi
  rw [mem_support]
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h₁.1
  · exact h₁.2.1
  · exact h₁.2.2
  · exact h₂.2.2
  · exact h₂.2.1
  · exact h₂.1

/-- Uniform synthesis on every sufficiently separated box if one required
position is frozen. The bound can depend on the ten original intervals. -/
theorem missing (hv : ∀ L : RawBox 5, L.Stable → L.Solved)
    (hl : (low K).Stable) (hh : (high K).Stable) (hm : ¬ core ⊆ support K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ∀ hp : 0 < h, h < δ → (family K hp).Solved := by
  by_cases he : Active (low K)
  · have hu := fun hh' ↦ hm (forced he hh')
    have h₁ : (low K.flip).Stable := by rw [flip_low]; exact RawBox.stable_flip hh
    have h₂ : (high K.flip).Stable := by rw [flip_high]; exact RawBox.stable_flip hl
    obtain ⟨δ,hδ,hb⟩ := positive h₁ h₂ (hv _ h₂) hu
    refine ⟨δ,hδ,fun h hp ht ↦ ?_⟩
    obtain ⟨b,hw⟩ := hb h hp ht
    exact (hw.flip hp).solved hp
  obtain ⟨δ,hδ,hb⟩ := positive hl hh (hv _ hh) he
  refine ⟨δ,hδ,fun h hp ht ↦ ?_⟩
  obtain ⟨b,hw⟩ := hb h hp ht
  exact hw.solved hp

end
end SPR.N9.Separated
