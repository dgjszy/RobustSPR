import SPR.N9.Separated.Template
import SPR.General.Split.Stability

/-!
# Safety of the enlarged local block
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

open General.Split

def grid : Grid ℝ 3 0 := ⟨![1,12,156], 0, 0⟩

theorem valid : grid.Regular := by
  refine ⟨?_, Fin.strictMono_iff_lt_succ.mpr ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · intro i
    fin_cases i <;> norm_num [grid]
  intro i
  fin_cases i
  · exact (by norm_num : (1 : ℝ) < 12)
  · exact (by norm_num : (12 : ℝ) < 156)

private theorem sum0 (f : Fin (length 5 0) → ℝ) :
    ∑ i, f i = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) := Fin.sum_univ_three f

private theorem sum1 (f : Fin (length 5 1) → ℝ) :
    ∑ i, f i = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) := Fin.sum_univ_three f

/-- All input boxes lie inside this stable outer block on either reading. -/
theorem safe : outer.Stable := by
  apply stable_of_separated (by decide) valid
  all_goals
    intro i
    unfold gap Axis.value Axis.radius
    simp only [sum0,sum1]
    fin_cases i <;> norm_num [sign,grid,part,power,outer,Matrix.cons_val]

end
end SPR.N9.Separated
