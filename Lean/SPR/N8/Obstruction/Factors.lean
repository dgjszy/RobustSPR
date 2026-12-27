import SPR.N8.Obstruction.System
import SPR.N8.Obstruction.Squares

/-!
# The four simultaneous square factorizations

Each index of the common grid belongs to precisely one prescribed
corner. Its selected roots are positive and distinct. The four residual
polynomials are certified nonnegative on the whole closed ray, even at
the divided roots. The degree estimates charge each selected index twice.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The positions assigned to a particular actual vertex. -/
def PhaseChart.hits (k : PhaseChart) (p q : ℕ) (e o : Bool) : Finset (Fin k.rows) :=
  Finset.univ.filter fun i ↦ quadrantEvenNegative (k.cell p q i) = e ∧
    quadrantOddNegative (k.cell p q i) = o

theorem PhaseChart.total_hits (k : PhaseChart) (p q : ℕ) :
    (k.hits p q false false).card + (k.hits p q false true).card +
      (k.hits p q true false).card + (k.hits p q true true).card = k.rows := by
  classical
  have hh (e o : Bool) : (k.hits p q e o).card = ∑ i : Fin k.rows,
      if quadrantEvenNegative (k.cell p q i) = e ∧
        quadrantOddNegative (k.cell p q i) = o then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [hits]
  rw [hh,hh,hh,hh,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (show (∑ _ : Fin k.rows, (1 : ℕ)) = k.rows by simp)
  apply Finset.sum_congr rfl
  intro i _
  cases quadrantEvenNegative (k.cell p q i) <;>
    cases quadrantOddNegative (k.cell p q i) <;> decide

namespace FiniteSystem

variable {K : Box 8} {b : ℝ[X]} {k : PhaseChart} {p q : ℕ}
  (S : FiniteSystem K b k p q)

/-- The corner at an assigned index vanishes at its prescribed position. -/
theorem vanishes (e o : Bool) {i : Fin k.rows} (hi : i ∈ k.hits p q e o) :
    (View.spectrum K b false e o).eval (S.rows.x i) = 0 := by
  obtain ⟨he,ho⟩ := (Finset.mem_filter.mp hi).2
  have h (a c : Bool) : View.spectrum K b false a c =
      evenAxis b * evenEnd K a + X * oddAxis b * oddEnd K c := by cases c <;> rfl
  rw [h,← he,← ho,eval_add,eval_mul,eval_mul,eval_mul,eval_X,S.rows.even,S.rows.odd]
  ring

include S in
theorem nonzero (e o : Bool) : View.spectrum K b false e o ≠ 0 := by
  have hp : 0 < (evenAxis b).eval 0 := by
    simpa [← coeff_zero_eq_eval_zero,coeff_evenAxis] using S.constant
  have h : 0 < (View.spectrum K b false e o).eval 0 := by
    rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,zero_mul,zero_mul,add_zero]
    exact mul_pos hp (evenEnd_at_zero_pos S.bands.stable e)
  intro he
  simp [he] at h

include S in
theorem bound (e o : Bool) :
    (View.spectrum K b false e o).natDegree + k.dropTop ≤ 8 := by
  have hd := S.degree
  have hz : k.dropTop ≤ 1 := by cases k <;> decide
  have he := evenAxis_degree_le (le_refl b.natDegree)
  have ho := oddAxis_degree_le (le_refl b.natDegree)
  have h₁ := natDegree_mul_le.trans (Nat.add_le_add he (end_degree K e).1)
  have h₂ := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add natDegree_X.le ho)) (end_degree K (View.swap false o)).2)
  change (evenAxis b * evenEnd K e + X * oddAxis b * oddEnd K (View.swap false o)).natDegree +
    k.dropTop ≤ 8
  exact (Nat.add_le_add_right (natDegree_add_le ..) _).trans (by omega)

/-- First extract every selected square, then certify the smaller polynomial. -/
theorem factor (e o : Bool) :
    ∃ r : ℝ[X], View.spectrum K b false e o = contactSquares S.rows.x (k.hits p q e o) * r ∧
      2*(k.hits p q e o).card + r.natDegree + k.dropTop ≤ 8 ∧ Ray r.natDegree r := by
  obtain ⟨r,he,hd,hr⟩ := deflate_contacts S.rows.ordered.injective (k.hits p q e o)
    (S.spectra e o).nonneg (S.nonzero e o) (fun i hi ↦ ⟨S.rows.pos i,S.vanishes e o hi⟩)
  exact ⟨r,he,by rw [hd]; exact S.bound e o,hr⟩

/-- The four residuals have total degree at most fourteen in a regular chart
and twelve in the infinity chart. Each is for the very same reference. -/
theorem simultaneous :
    ∃ r : Bool → Bool → ℝ[X],
      (∀ e o, View.spectrum K b false e o = contactSquares S.rows.x (k.hits p q e o) * r e o ∧
        2*(k.hits p q e o).card + (r e o).natDegree + k.dropTop ≤ 8 ∧
          Ray (r e o).natDegree (r e o)) ∧
      (r false false).natDegree + (r false true).natDegree +
        (r true false).natDegree + (r true true).natDegree + 2*k.dropTop ≤ 14 := by
  choose r hr using S.factor
  refine ⟨r,hr,?_⟩
  have h := k.total_hits p q
  have ha := (hr false false).2.1
  have hb := (hr false true).2.1
  have hc := (hr true false).2.1
  have hd := (hr true true).2.1
  have hg : k.rows + k.dropTop = 9 := by
    rcases S.residual with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  omega

end FiniteSystem
end
end SPR.N8
