import SPR.General.Split.Stability

/-!
# A sextic with only the linear and fourth powers free
-/

namespace SPR.N6.Two

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Integer endpoints in ascending powers. -/
def lo : Fin 7 → ℝ :=
  ![6843648000, 61579001, 7987034000, 62042000, 121245001, 463000, 463000]

def hi : Fin 7 → ℝ :=
  ![6843648000, 355583999, 7987034000, 62042000, 1143848999, 463000, 463000]

def box : RawBox 6 where
  lower := lo
  upper := hi
  positive i := by fin_cases i <;> norm_num [lo]
  ordered i := by fin_cases i <;> norm_num [lo,hi]

theorem positions (i : Fin 7) : box.lower i < box.upper i ↔ i.val = 1 ∨ i.val = 4 := by
  fin_cases i <;> norm_num [box,lo,hi]

def corner (u v : Bool) : Fin 7 → ℝ :=
  ![6843648000, if v then 355583999 else 61579001, 7987034000, 62042000,
    if u then 1143848999 else 121245001, 463000, 463000]

theorem member (u v : Bool) : box.Contains (polynomial (n := 6) (corner u v)) := by
  apply box.contains_polynomial
  intro i
  cases u <;> cases v <;> fin_cases i <;> norm_num [box,lo,hi,corner]

private def grid : Grid ℝ 4 0 := ⟨![1,6,128,133],0,0⟩

private theorem valid : grid.Regular := by
  refine ⟨?_, Fin.strictMono_iff_lt_succ.mpr ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · intro i
    fin_cases i <;> norm_num [grid]
  intro i
  fin_cases i
  · exact (by norm_num : (1 : ℝ) < 6)
  · exact (by norm_num : (6 : ℝ) < 128)
  · exact (by norm_num : (128 : ℝ) < 133)

private theorem sum0 (f : Fin (length 6 0) → ℝ) :
    ∑ i, f i = f (0 : Fin 4) + f (1 : Fin 4) + f (2 : Fin 4) + f (3 : Fin 4) :=
  Fin.sum_univ_four f

private theorem sum1 (f : Fin (length 6 1) → ℝ) :
    ∑ i, f i = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three f

/-- The four cuts work for the entire real box. -/
theorem stable : box.Stable := by
  apply stable_of_separated (by decide) valid
  all_goals
    intro i
    unfold gap Axis.value Axis.radius
    simp only [sum0,sum1]
    fin_cases i <;> norm_num [sign,grid,part,power,box,lo,hi,Matrix.cons_val]

end
end SPR.N6.Two
