import SPR.N9.StaticEnd.Moments
import SPR.N9.StaticEnd.Equivalence

/-!
# A symmetric five by five linear test for the full problem

For fixed data, only one quartic coefficient vector remains. The
matrix entry in row k and column j depends on k+j. A kernel vector
must satisfy ten strict linear sign tests.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General

namespace Grid
variable (L : Grid)

def entry (n : ℕ) :=
  ∑ i, L.b i / (L.a i * L.den i) * L.t i ^ n

theorem hankel {G : ℝ[X]} (hd : G.natDegree ≤ 4) (k : ℕ) :
    L.form G (X ^ k) =
      ∑ j ∈ Finset.range 5, L.entry (k + j) * G.coeff j := by
  simp only [entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mass, eval_pow, eval_X, eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem by_coefficients {G : ℝ[X]} (hd : G.natDegree ≤ 4) :
    L.kernel G ↔ ∀ k : ℕ, k ≤ 4 →
      ∑ j ∈ Finset.range 5, L.entry (k + j) * G.coeff j = 0 := by
  simp_rw [kernel, L.hankel hd]

/-- The two families of moment equations use exactly the same masses. -/
structure Fits (F G : ℝ[X]) : Prop where
  degreeF : F.natDegree ≤ 4
  degreeG : G.natDegree ≤ 4
  eq : ∀ i, L.a i * F.eval (L.t i) + L.b i * G.eval (L.t i) = 0
  sign : ∀ i, 0 < (-1 : ℝ) ^ i.val * (-(L.a i * G.eval (L.t i)))

namespace Fits
variable {L} {F G : ℝ[X]} (H : L.Fits F G)
include H

theorem mass_pos (i : Fin 10) : 0 < L.mass G i := by
  have hs := H.sign i
  have hn := signed_nodeDenominator_pos L.ordered i
  have he : (-1 : ℝ) ^ (10 - 1 - i.val) = -((-1 : ℝ) ^ i.val) := by
    fin_cases i <;> norm_num
  rw [he] at hn
  have hp : 0 < G.eval (L.t i) * (L.a i * L.den i) := by
    apply pos_of_mul_pos_left _ (sq_nonneg ((-1 : ℝ) ^ i.val))
    unfold den
    convert mul_pos hs hn using 1
    ring
  rcases mul_pos_iff.mp hp with h|h
  · exact div_pos h.1 h.2
  exact div_pos_of_neg_of_neg h.1 h.2

theorem regular (i : Fin 10) : L.a i ≠ 0 ∧ G.eval (L.t i) ≠ 0 := by
  have hp := H.mass_pos i
  constructor <;> intro hz <;> simp [mass, hz] at hp

theorem admits : L.admits G := by
  refine ⟨H.degreeG, H.mass_pos, ?_⟩
  intro k hk
  have hd : ((-F) * X ^ k).natDegree ≤ 8 := by
    apply natDegree_mul_le.trans
    rw [natDegree_neg, natDegree_X_pow]
    exact Nat.add_le_add H.degreeF hk
  refine Eq.trans ?_ (sum_eval_div_nodeDenominator (k := 8) L.ordered.injective hd)
  apply Finset.sum_congr rfl
  intro i _
  rw [mass, eval_mul, eval_neg]
  change _ = _ / L.den i
  have ha := (H.regular i).1
  have hd' := L.nz i
  field_simp
  linear_combination (X ^ k : ℝ[X]).eval (L.t i) * H.eq i

end Fits
end Grid

theorem Circuit.to_grid (C : Circuit) :
    ∃ L : Grid, L.M = C.M ∧ L.rev = C.rev ∧ L.t = C.t ∧ L.Fits C.F C.G := by
  choose e o h using C.rows
  exact ⟨⟨C.M,C.rev,C.t,C.ordered,C.start,e,o⟩,rfl,rfl,rfl,
    C.degreeF,C.degreeG,fun i => (h i).1,fun i => (h i).2⟩

theorem hankel_criterion : ¬ SPR.General.P 9 ↔ ∃ (L : Grid) (G : ℝ[X]), L.admits G := by
  constructor
  · intro hf
    obtain ⟨C⟩ := from_failure hf
    obtain ⟨L,_,_,_,h⟩ := C.to_grid
    exact ⟨L,C.G,h.admits⟩
  rintro ⟨L,G,h⟩ hp
  exact Grid.obstruction h (hp L.M.box L.M.stable)

end
end SPR.N9.StaticEnd
