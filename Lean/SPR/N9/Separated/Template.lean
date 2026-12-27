import SPR.N9.Separated.Missing

/-!
# Independent integer intervals with prescribed frozen positions

The inner and outer local blocks differ only at the two optional powers.
The ten-coordinate template records the central pair just once.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def lo5 : Fin 6 → ℝ := ![1000,201501000,15600000,201600000,100000,100000]
def hi5 : Fin 6 → ℝ := ![14399000,2246399000,15600000,201600000,1200000,1200000]

def inner : RawBox 5 where
  lower := lo5
  upper := hi5
  positive i := by fin_cases i <;> norm_num [lo5]
  ordered i := by fin_cases i <;> norm_num [lo5,hi5]

def outer : RawBox 5 where
  lower := ![1000,201501000,15599999,201599999,100000,100000]
  upper := ![14399000,2246399000,15600001,201600001,1200000,1200000]
  positive i := by fin_cases i <;> norm_num
  ordered i := by fin_cases i <;> norm_num

def lo9 : Vec := ![1000,201501000,15600000,201600000,100000,
  100000,201600000,15600000,201501000,1000]

def hi9 : Vec := ![14399000,2246399000,15600000,201600000,1200000,
  1200000,201600000,15600000,2246399000,14399000]

def bump (S : Finset (Fin 10)) (i : Fin 10) : ℝ := if i ∈ S ∧ i ∉ core then 1 else 0

theorem bump_range (S : Finset (Fin 10)) (i : Fin 10) : 0 ≤ bump S i ∧ bump S i ≤ 1 := by
  unfold bump
  split <;> norm_num

def sample (S : Finset (Fin 10)) : RawBox 9 where
  lower i := lo9 i
  upper i := hi9 i + bump S i
  positive i := by fin_cases i <;> norm_num [lo9]
  ordered i := by
    apply le_add_of_le_of_nonneg _ (bump_range _ _).1
    fin_cases i <;> norm_num [lo9,hi9]

private theorem base_active (i : Fin 10) : lo9 i < hi9 i ↔ i ∈ core := by
  fin_cases i <;> norm_num [lo9,hi9,core] <;> decide

theorem sample_support {S : Finset (Fin 10)} (h : core ⊆ S) : support (sample S) = S := by
  ext i
  rw [mem_support]
  change lo9 i < hi9 i + bump S i ↔ i ∈ S
  by_cases hi : i ∈ core
  · have h₁ := (base_active i).mpr hi
    exact iff_of_true (lt_add_of_lt_of_nonneg h₁ (bump_range S i).1) (h hi)
  have h₁ : lo9 i = hi9 i := by
    have he : lo9 i ≤ hi9 i := by fin_cases i <;> norm_num [lo9,hi9]
    exact he.antisymm (le_of_not_gt (fun hh ↦ hi ((base_active i).mp hh)))
  by_cases he : i ∈ S <;> simp [bump, hi, he, h₁]

end
end SPR.N9.Separated
