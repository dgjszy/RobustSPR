import SPR.N9.StaticEnd.Positive

/-!
# Ten by ten physical evaluation matrix

Keep the last column for the leading coefficient of the second block.
Replacing just this column preserves its cofactors, also for a singular table.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Polynomial Matrix

abbrev Vec := Fin 10 → ℝ
abbrev Mat := Matrix (Fin 10) (Fin 10) ℝ

/-- The five first-axis and five second-axis columns. -/
def table (L : Grid) : Mat :=
  Matrix.of fun i => Fin.addCases (m := 5) (n := 5)
    (fun j => L.a i * L.t i ^ j.val) (fun j => L.b i * L.t i ^ j.val)

def joinBlocks (E O : ℝ[X]) : Vec :=
  Fin.addCases (m := 5) (n := 5) (fun j => E.coeff j.val) (fun j => O.coeff j.val)

def blockPoly (v : Fin 5 → ℝ) : ℝ[X] := ∑ j, C (v j) * X ^ j.val
def fstPoly (v : Vec) := blockPoly fun i => v (Fin.castAdd 5 i)
def sndPoly (v : Vec) := blockPoly fun i => v (Fin.natAdd 5 i)

theorem blockPoly_degree (v : Fin 5 → ℝ) : (blockPoly v).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem blockPoly_coeff (v : Fin 5 → ℝ) (i : Fin 5) :
    (blockPoly v).coeff i.val = v i := by
  simp [blockPoly, finsetSum_coeff, Fin.val_inj]

theorem recover_vector (v : Vec) : joinBlocks (fstPoly v) (sndPoly v) = v := by
  funext i
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ i
  · intro j
    rw [joinBlocks, Fin.addCases_left, fstPoly, blockPoly_coeff]
  intro j
  rw [joinBlocks, Fin.addCases_right, sndPoly, blockPoly_coeff]

theorem last_coeff (E O : ℝ[X]) : joinBlocks E O 9 = O.coeff 4 := by
  change joinBlocks E O (Fin.natAdd 5 (4 : Fin 5)) = _
  rw [joinBlocks, Fin.addCases_right]
  rfl

theorem apply_blocks (L : Grid) {E O : ℝ[X]} (he : E.natDegree ≤ 4)
    (ho : O.natDegree ≤ 4) (i : Fin 10) :
    (L.table *ᵥ joinBlocks E O) i = L.a i * E.eval (L.t i) + L.b i * O.eval (L.t i) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le he), eval_eq_sum_range' (Nat.lt_succ_of_le ho),
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_add (a := 5) (b := 5)]
  simp only [table, of_apply, joinBlocks, Fin.addCases_left, Fin.addCases_right,
    Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

/-- A last-column cofactor, expressed as a determinant with a unit column. -/
def signedMinor (A : Mat) (i : Fin 10) := A.cramer (Pi.single i 1) 9

theorem unchanged (A : Mat) (y : Vec) (i : Fin 10) :
    signedMinor (A.updateCol 9 y) i = signedMinor A i := by
  rw [signedMinor, signedMinor, cramer_apply, cramer_apply]
  congr 1
  ext j k
  by_cases h : k = 9 <;> simp [h]

theorem signedMinor_eq (A : Mat) (i : Fin 10) : signedMinor A i = A.adjugate 9 i := by
  rw [signedMinor, cramer_eq_adjugate_mulVec]
  simp [mulVec, dotProduct, Pi.single_apply]

theorem last_expansion (A : Mat) (v : Vec) :
    ∑ i, signedMinor A i * (A *ᵥ v) i = A.det * v 9 := by
  simp_rw [signedMinor_eq]
  change (A.adjugate *ᵥ A *ᵥ v) 9 = _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rfl

/-- Strict sign implication, with no division or nonsingularity assumption. -/
def oriented (L : Grid) : Prop :=
  (∀ i, 0 < signedMinor L.table 0 * signedMinor L.table i) →
    0 < signedMinor L.table 0 * L.table.det

end
end SPR.N9.StaticEnd.Grid
