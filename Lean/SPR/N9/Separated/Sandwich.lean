import SPR.N9.Separated.Limit
import SPR.N9.Separated.Template

/-!
# Both readings have the same inner and outer bounds
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

/-- All optional widths are paid for by the strict gaps of the outer box. -/
structure Between (L : RawBox 5) : Prop where
  same : L.lower = inner.lower
  inside : ∀ i, inner.upper i ≤ L.upper i
  outside : ∀ i, L.upper i ≤ outer.upper i

private theorem outer_lower (i : Fin 6) : outer.lower i ≤ inner.lower i := by
  fin_cases i <;> norm_num [outer,inner,lo5]

theorem Between.stable {L : RawBox 5} (h : Between L) (hs : outer.Stable) : L.Stable := by
  intro a ha
  apply hs
  refine ⟨ha.1,fun i ↦ ⟨?_,(ha.2 i).2.trans (h.outside i)⟩⟩
  have hi := (ha.2 i).1
  rw [h.same] at hi
  exact (outer_lower _).trans hi

theorem Between.hard {L : RawBox 5} (h : Between L) (hh : Hard inner) : Hard L := by
  intro u hu
  apply hh
  intro a ha
  apply hu
  rw [h.same]
  exact ⟨ha.1,fun i ↦ (ha.2 i).trans (h.inside i)⟩

private theorem fill {S : Finset (Fin 10)} {L : RawBox 5} (f : Fin 6 → Fin 10)
    (ha : L.lower = inner.lower) (hb : ∀ i, L.upper i = hi5 i + bump S (f i))
    (hc : ∀ i, i = 2 ∨ i = 3 ∨ f i ∈ core) : Between L := by
  refine ⟨ha,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [hb]
    exact le_add_of_nonneg_right (bump_range _ _).1
  rw [hb]
  rcases hc i with rfl | rfl | he
  · exact (add_le_add_right (bump_range _ _).2 _).trans (by
      change (15600000 : ℝ) + 1 ≤ 15600001
      norm_num)
  · exact (add_le_add_right (bump_range _ _).2 _).trans (by
      change (201600000 : ℝ) + 1 ≤ 201600001
      norm_num)
  rw [show bump S (f i) = 0 by simp [bump,he],add_zero]
  fin_cases i <;> norm_num [outer,hi5]

theorem left_between (S : Finset (Fin 10)) : Between (low (sample S)) := by
  apply fill (S := S) (fun i ↦ ⟨i.val,by omega⟩)
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  intro i
  fin_cases i <;> norm_num [core] <;> decide

theorem right_between (S : Finset (Fin 10)) : Between (low (sample S).flip) := by
  apply fill (S := S) (fun i ↦ (⟨i.val,by omega⟩ : Fin 10).rev)
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  intro i
  fin_cases i <;> norm_num [core,Fin.rev] <;> decide

end
end SPR.N9.Separated
