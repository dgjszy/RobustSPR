import SPR.General.Split.Stability

/-!
# A three - interval quintic block

Only the constant, linear, and fourth coefficients move. The same three
separators work for every member of the independent closed box. Six actual
rows will exclude every nonzero polynomial of degree at most four.
-/

namespace SPR.N5.Block

open Polynomial General General.WideBoxes General.RadiusBound General.Split

noncomputable section

/-- Endpoints in ascending order, in integer units. -/
def lo : Fin 6 → ℝ := ![1, 43901, 42000, 44000, 101, 100]

def hi : Fin 6 → ℝ := ![39999, 839999, 42000, 44000, 1999, 100]

def box : RawBox 5 where
  lower := lo
  upper := hi
  positive i := by fin_cases i <;> norm_num [lo]
  ordered i := by fin_cases i <;> norm_num [lo, hi]

theorem support (i : Fin 6) : box.lower i < box.upper i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)) := by
  fin_cases i <;> norm_num [box, lo, hi] <;> decide

private def grid : Grid ℝ 3 0 := ⟨![1, 20, 420], Fin.elim0, Fin.elim0⟩

private theorem regular : grid.Regular := by
  refine ⟨?_, Fin.strictMono_iff_lt_succ.mpr ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · intro i
    fin_cases i <;> norm_num [grid]
  · intro i
    fin_cases i
    · exact (by norm_num : (1 : ℝ) < 20)
    · exact (by norm_num : (20 : ℝ) < 420)

private theorem sum0 (f : Fin (length 5 0) → ℝ) :
    ∑ i, f i = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three f

private theorem sum1 (f : Fin (length 5 1) → ℝ) :
    ∑ i, f i = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three f

/-- Strict interlacing throughout the original box, including the corners. -/
theorem stable : box.Stable := by
  apply stable_of_separated (by decide) regular
  all_goals
    intro i
    unfold gap Axis.value Axis.radius
    simp only [sum0, sum1]
    fin_cases i <;>
      norm_num [sign, grid, part, power, box, lo, hi, Matrix.cons_val]

/-- Select independently the small or large value on each physical axis. -/
def corner (u v : Bool) : Fin 6 → ℝ :=
  ![if u then 39999 else 1, if v then 839999 else 43901, 42000, 44000,
    if u then 1999 else 101, 100]

theorem corner_mem (u v : Bool) : box.Contains (polynomial (n := 5) (corner u v)) := by
  apply box.contains_polynomial
  intro i
  cases u <;> cases v <;> fin_cases i <;> norm_num [box, lo, hi, corner]

end
end SPR.N5.Block
