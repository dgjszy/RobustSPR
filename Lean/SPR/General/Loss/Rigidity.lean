import SPR.General.Loss.Given
import SPR.General.Loss.Kernel

/-!
# Rigidity of the weak ray

Nonnegativity on just the selected rows already forces a test to be a
scalar multiple. In particular, two distinct weak directions imply a
strict solution for the input box itself.
-/

namespace SPR.General.Loss

open Polynomial

variable {n : ℕ} {K : Box n} {b f : ℝ[X]}

theorem compact_zero {p : ℝ[X]} (hd : p.natDegree ≤ n)
    (hz : compactScalarPolynomial n p = 0) : p = 0 := by
  let x : Fin (n + 1) → ℝ := fun i ↦ i.val
  have hx : Function.Injective x := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx ?_ ?_
  · intro i
    have hp : 0 ≤ x i := Nat.cast_nonneg _
    have h := congrArg (eval (x i / (1+x i))) hz
    rw [eval_compactScalarPolynomial,compactScalarEval_at_physical hd hp,eval_zero] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  · rw [Fintype.card_fin]
    exact hd.trans_lt (Nat.lt_succ_self _)

namespace Alternating

variable (A : Alternating K b)

/-- A nonnegative reading has to vanish at every selected row. -/
theorem tight (hn : 1 ≤ n) (v : RowSpace n)
    (h : ∀ i, 0 ≤ rowDot (compactRow (A.row i).den (A.nodes i)) v) (i : Fin (n + 1)) :
    rowDot (compactRow (A.row i).den (A.nodes i)) v = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (A.weight_pos j).le (h j))).mp (A.zero_dot hn v) i (Finset.mem_univ _)
  exact (mul_eq_zero.mp hz).resolve_left (A.weight_pos i).ne'

theorem rigid (h : Reference K b) (hd : f.natDegree ≤ n)
    (hf : ∀ i, 0 ≤ rowDot (compactRow (n := n) (A.row i).den (A.nodes i))
      (fun j ↦ f.coeff j)) : ∃ c : ℝ, f = b * C c := by
  have hn := h.order
  apply h.kernel hd
  apply compact_zero (det_degree h.degree hd)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ A.ordered.injective ?_ ?_
  · intro i
    have ht := A.tight (by omega) _ hf i
    rw [nodes,(A.row i).test,numeratorPoly_eq_of_degree hd] at ht
    rw [eval_compactScalarPolynomial]
    exact (mul_eq_zero.mp ht).resolve_left (A.row i).nz
  · rw [Fintype.card_fin]
    exact (compactScalarPolynomial_degree_le _ _).trans_lt (by omega)

include A in
/-- On this box all nonzero weak solutions are positive multiples. -/
theorem weak_ray (h : Reference K b) (hf : f ≠ 0) (hd : f.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ∃ c : ℝ, 0 < c ∧ f = b * C c := by
  obtain ⟨c,he⟩ := A.rigid h hd fun i ↦
    nonnegative_rows h.stable hd hw _ (K.compactRow_mem (A.row i).mem (A.row i).axis)
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  have hp := (weak_numerator_degree ha.1 ha.2.1 (h.stable _ ha) hd hf (hw _ ha)).1
  rw [he,leadingCoeff_mul,leadingCoeff_C] at hp
  exact ⟨c,pos_of_mul_pos_right hp h.lead.1.le,he⟩

end Alternating

/-- No endpoint or nondegeneracy assumption is needed on the input box. -/
theorem hasSPR_of_two_weak (hn : 3 ≤ n) (hs : K.Stable) (hb : b ≠ 0) (hf : f ≠ 0)
    (hd : b.natDegree ≤ n) (he : f.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    (hv : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hne : ∀ c : ℝ, 0 < c → f ≠ b * C c) : K.HasSPR := by
  by_contra hl
  obtain ⟨h,⟨A⟩⟩ := (failure_iff_given_weak hn hs hb hd hw).mp hl
  obtain ⟨c,hc,heq⟩ := A.weak_ray h hf he hv
  exact hne c hc heq

end SPR.General.Loss

