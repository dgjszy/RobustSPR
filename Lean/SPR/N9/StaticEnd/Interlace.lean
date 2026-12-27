import SPR.N9.StaticEnd.Residue

/-!
# Signs in the basis of omitted root factors

The four directions are orthogonal for the principal section of the
same measured form. The parity of the number of nodes on either side
of each root determines the sign.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.RadiusBound

structure Interleave (F G : ℝ[X]) (x y : Fin 4 → ℝ) : Prop where
  rootsF : ∀ i, F.eval (x i) = 0
  rootsG : ∀ i, G.eval (y i) = 0
  tops : 0 < F.coeff 4 * G.coeff 4
  left : ∀ i, x i < y i
  right : ∀ i j, i < j → y i < x j

namespace Interleave
variable {F G : ℝ[X]} {x y : Fin 4 → ℝ} (H : Interleave F G x y)
include H

theorem first_mono : StrictMono x := fun i j h => (H.left i).trans (H.right i j h)

theorem second_mono : StrictMono y := fun i j h => (H.right i j h).trans (H.left j)

theorem sign (hf : F.natDegree ≤ 4) (i : Fin 4) :
    0 < G.coeff 4 * (F.eval (y i) * (nodeOmit y i).eval (y i)) := by
  have hp : 0 < ∏ j ∈ Finset.univ.erase i, ((y i - x j) * (y i - y j)) := by
    apply Finset.prod_pos
    intro j hj
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h|h
    · exact mul_pos (sub_pos.mpr ((H.left j).trans (H.second_mono h)))
        (sub_pos.mpr (H.second_mono h))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (H.right _ _ h)) (sub_neg.mpr (H.second_mono h))
  rw [Finset.prod_mul_distrib] at hp
  have he := Shift.factor H.first_mono.injective hf H.rootsF
  rw [he, eval_mul, eval_C, eval_nodeProduct, eval_nodeOmit,
    ← Finset.mul_prod_erase _ (fun j => y i - x j) (Finset.mem_univ i)]
  convert mul_pos (mul_pos H.tops (sub_pos.mpr (H.left i))) hp using 1
  ring

theorem quotient (hg : G.natDegree ≤ 4) (i : Fin 4) :
    G = (X - C (y i)) * (C (G.coeff 4) * nodeOmit y i) := by
  rw [mul_left_comm, nodeOmit_factor]
  exact Shift.factor H.second_mono.injective hg H.rootsG

theorem leading : G.coeff 4 ≠ 0 := right_ne_zero_of_mul H.tops.ne'

/-- A diagonal congruence without division by a signed quantity. -/
theorem directions {L : Grid} (h : L.Fits F G) (i : Fin 4) :
    0 < L.nodal (y i) * L.form (nodeOmit y i) (nodeOmit y i) ∧
      ∀ j, i ≠ j → L.form (nodeOmit y i) (nodeOmit y j) = 0 := by
  have hd (j : Fin 4) : (nodeOmit y j).natDegree ≤ 4 := by
    simpa using nodeOmit_degree_le y j
  have he (j : Fin 4) :
      G.coeff 4 * (L.nodal (y i) * L.form (nodeOmit y i) (nodeOmit y j)) =
        F.eval (y i) * (nodeOmit y j).eval (y i) := by
    rw [← h.represent (H.quotient h.degreeG i) (hd j), mul_left_comm]
    congr 1
    rw [Grid.form, Grid.form, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Grid.mass, Grid.mass, eval_mul, eval_C]
    ring
  constructor
  · apply pos_of_mul_pos_right _ (sq_nonneg (G.coeff 4))
    rw [sq, mul_assoc, he i]
    exact H.sign h.degreeF i
  intro j hij
  have hh := he j
  rw [eval_nodeOmit_other hij.symm, mul_zero] at hh
  have hn : L.nodal (y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
    sub_ne_zero.mpr (h.off (H.quotient h.degreeG i) k)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left H.leading)).resolve_left hn

end Interleave
end
end SPR.N9.StaticEnd
