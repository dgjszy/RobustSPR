import SPR.General.Loss.Support

/-!
# Alternation and the original weights

The last sign fixes the other signs. Sorting keeps the original weights
exactly. Conversely, any such ordered rows admit a single strictly positive
relation for all physical numerator coefficients, even after reselection.
-/

namespace SPR.General.Loss

open Polynomial

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

/-- The support is ordered by compactified squared frequency, endpoints included. -/
structure Alternating (K : Box n) (b : ℝ[X]) where
  row : Fin (n + 1) → Row K b
  phase : ℝ
  ordered : StrictMono (fun i ↦ (row i).coord)
  signed : ∀ i, 0 < phase * ((-1 : ℝ) ^ (n - i.val) * (row i).scale)

private theorem constant_moment (hn : 1 ≤ n) {u μ : Fin (n + 1) → ℝ}
    (hμ : ∀ p : ℝ[X], p.natDegree ≤ n - 1 → ∑ i, μ i * p.eval (u i) = 0)
    (i j : Fin (n + 1)) :
    μ i * nodeDenominator u i = μ j * nodeDenominator u j := by
  cases n with
  | zero => omega
  | succ k => exact zero_moment_mul_nodeDenominator (k := k) hμ i j

private theorem annihilate (hn : 1 ≤ n) {u : Fin (n + 1) → ℝ}
    (hu : Function.Injective u) {p : ℝ[X]} (hp : p.natDegree ≤ n - 1) :
    ∑ i, p.eval (u i) / nodeDenominator u i = 0 := by
  cases n with
  | zero => omega
  | succ k => exact sum_eval_div_nodeDenominator (k := k) hu hp

namespace Alternating

variable (A : Alternating K b)

/-- The compact nodes, in the original physical coordinate. -/
def nodes (i : Fin (n + 1)) : ℝ := (A.row i).coord

/-- Unnormalized weight of a physical row. -/
def weight (i : Fin (n + 1)) : ℝ :=
  A.phase / ((A.row i).scale * nodeDenominator A.nodes i)

theorem weight_pos (i : Fin (n + 1)) : 0 < A.weight i := by
  have hsign : 0 < (-1 : ℝ) ^ (n - i.val) * nodeDenominator A.nodes i :=
    signed_nodeDenominator_pos A.ordered i
  have hp : 0 < A.phase * ((A.row i).scale * nodeDenominator A.nodes i) := by
    have hs : (-1 : ℝ) ^ (n - i.val) * (-1) ^ (n - i.val) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ < _ := mul_pos (A.signed i) hsign
      _ = ((-1 : ℝ) ^ (n - i.val) * (-1) ^ (n - i.val)) *
          (A.phase * ((A.row i).scale * nodeDenominator A.nodes i)) := by ring
      _ = _ := by rw [hs,one_mul]
  rcases mul_pos_iff.mp hp with h | h
  · exact div_pos h.1 h.2
  · exact div_pos_of_neg_of_neg h.1 h.2

/-- The same physical weights work for every numerator. -/
theorem zero_dot (hn : 1 ≤ n) (f : RowSpace n) :
    ∑ i, A.weight i * rowDot (compactRow (A.row i).den (A.nodes i)) f = 0 := by
  let p := compactScalarPolynomial (n - 1) (det b (numeratorPoly f))
  have hp : p.natDegree ≤ n - 1 := compactScalarPolynomial_degree_le _ _
  calc
    _ = ∑ i, A.phase * (p.eval (A.nodes i) / nodeDenominator A.nodes i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hd : nodeDenominator A.nodes i ≠ 0 := nodeDenominator_ne_zero A.ordered.injective i
      rw [weight,show A.nodes i = (A.row i).coord from rfl,(A.row i).test]
      unfold p
      rw [eval_compactScalarPolynomial]
      field_simp [(A.row i).nz]
    _ = 0 := by
      rw [← Finset.mul_sum,annihilate (u := A.nodes) hn A.ordered.injective hp,mul_zero]

theorem zero_rows (hn : 1 ≤ n) :
    ∑ i, A.weight i • compactRow (n := n) (A.row i).den (A.nodes i) = 0 := by
  funext j
  simpa [rowDot,Pi.single_apply,Finset.sum_apply] using A.zero_dot hn (Pi.single j 1)

include A in
theorem failure (h : Reference K b) : ¬ K.HasSPR := by
  intro hs
  obtain ⟨f,hf⟩ := K.strictRows_of_hasSPR h.stable hs
  have hn := h.order
  have ht (i : Fin (n + 1)) :
      0 < A.weight i * rowDot (compactRow (A.row i).den (A.nodes i)) f :=
    mul_pos (A.weight_pos i) (hf _ (K.compactRow_mem (A.row i).mem (A.row i).axis))
  exact (Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty).ne' (A.zero_dot (by omega) f)

end Alternating

/-- The original probabilities are recovered, without changing their normalization. -/
theorem Support.alternating {D : K.ContactCertificate} (S : Support D b) :
    ∃ A : Alternating K b, ∃ e : Fin (n + 1) ≃ Fin D.count,
      (∀ i, A.row i = S.row (e i)) ∧ (∀ i, A.weight i = D.weight (e i)) := by
  obtain ⟨e,he⟩ := S.sorted
  let r (i : Fin (n + 1)) := S.row (e i)
  let u (i : Fin (n + 1)) := (r i).coord
  let μ (i : Fin (n + 1)) := D.weight (e i) * (r i).scale
  have hu : StrictMono u := by simpa only [u,r,S.coord,Function.comp_def] using he
  have hm (p : ℝ[X]) (hp : p.natDegree ≤ n - 1) :
      ∑ i, μ i * p.eval (u i) = 0 := by
    simpa only [μ,u,r,S.coord] using
      (Equiv.sum_comp e (fun j ↦ D.weight j * (S.row j).scale * p.eval (D.coordinate j))).trans
        (S.moment hp)
  let c := μ 0 * nodeDenominator u 0
  have hn := S.ref.order
  have hc (i : Fin (n + 1)) : μ i * nodeDenominator u i = c :=
    constant_moment (by omega) hm i 0
  have hpos (i : Fin (n + 1)) : 0 < c * ((-1 : ℝ) ^ (n - i.val) * (r i).scale) := by
    rw [← hc i]
    have hd : 0 < (-1 : ℝ) ^ (n - i.val) * nodeDenominator u i :=
      signed_nodeDenominator_pos hu i
    calc
      _ < _ := mul_pos (mul_pos (D.weight_pos (e i)) (sq_pos_of_ne_zero (r i).nz)) hd
      _ = _ := by unfold μ; ring
  refine ⟨⟨r,c,hu,hpos⟩,e,fun _ ↦ rfl,?_⟩
  intro i
  change c / ((r i).scale * nodeDenominator u i) = D.weight (e i)
  apply (div_eq_iff (mul_ne_zero (r i).nz (nodeDenominator_ne_zero hu.injective i))).mpr
  rw [← hc i,← mul_assoc]

end
end SPR.General.Loss

