import SPR.General.Essential.Nodes
import SPR.General.Loss.Rigidity

/-!
# Every positive dependence spans the contact hyperplane

Repeated frequencies can be kept throughout. Coincident scale factors
have the same sign. Thus interpolation on the set of distinct nodes
requires at least n+1 different frequencies, including the ends.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]}

/-- A nonempty list of actual contacts with a strictly positive dependence. -/
structure Balance (K : RawBox n) (b : ℝ[X]) where
  count : ℕ
  start : Fin count
  node : Fin count → Node K b
  w : Fin count → ℝ
  pos : ∀ i, 0 < w i
  total : ∀ v : RowSpace n, ∑ i, w i * rowDot (node i).row v = 0

namespace Balance

variable (D : Balance K b)

/-- Distinct compactified coordinates used by this dependence. -/
def support : Finset ℝ := Finset.univ.image fun i ↦ (D.node i).x

theorem mem (i) : (D.node i).x ∈ D.support :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem moment (H : Weak K b) {P : ℝ[X]} (hd : P.natDegree ≤ n - 1) :
    ∑ i, D.w i * ((D.node i).l * P.eval (D.node i).x) = 0 := by
  obtain ⟨v, hv⟩ := Node.reproduce H hd
  simpa only [hv] using D.total v

/-- A test polynomial supported on a single coordinate gives a contradiction
on every list with too few distinct nodes. -/
theorem size (H : Weak K b) : n + 1 ≤ D.support.card := by
  classical
  by_contra! h
  let z := D.node D.start
  have hz : z.x ∈ D.support := D.mem _
  let P := Lagrange.basis D.support id z.x
  have hp : P.natDegree ≤ n - 1 := by
    unfold P
    rw [Lagrange.natDegree_basis Function.injective_id.injOn hz]
    omega
  have hm := D.moment H (P := P * C z.l)
    (by simpa [natDegree_mul_C z.ne] using hp)
  have ht (i) :
      D.w i * ((D.node i).l * (P * C z.l).eval (D.node i).x) =
        if (D.node i).x = z.x then D.w i * ((D.node i).l * z.l) else 0 := by
    rw [eval_mul, eval_C]
    split
    · rename_i he
      rw [he, show P.eval z.x = 1 from Lagrange.eval_basis_self Function.injective_id.injOn hz,
        one_mul]
    · rename_i he
      have hv : P.eval (D.node i).x = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (Ne.symm he) (D.mem i)
      rw [hv, zero_mul, mul_zero, mul_zero]
  simp_rw [ht] at hm
  apply (lt_irrefl (0 : ℝ))
  refine lt_of_lt_of_eq (Finset.sum_pos' ?_ ?_) hm
  · intro i _
    split
    · rename_i he
      exact (mul_pos (D.pos i) ((D.node i).same_sign z H he)).le
    · exact le_rfl
  · refine ⟨D.start, Finset.mem_univ _, ?_⟩
    rw [if_pos rfl]
    exact mul_pos (D.pos _) (mul_self_pos.mpr z.ne)

theorem vanish (H : Weak K b) {P : ℝ[X]} (hd : P.natDegree ≤ n)
    (hz : ∀ i, P.eval (D.node i).x = 0) : P = 0 := by
  let u : D.support → ℝ := Subtype.val
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (show Function.Injective u from Subtype.val_injective) ?_ ?_
  · rintro ⟨x, hx⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  · rw [Fintype.card_coe]
    exact hd.trans_lt (D.size H)

/-- A vector nonnegative on the listed rows is a multiple of the reference. -/
theorem line (H : Weak K b) {v : RowSpace n}
    (hv : ∀ i, 0 ≤ rowDot (D.node i).row v) :
    ∃ c : ℝ, numeratorPoly v = b * C c := by
  have hz (i) : rowDot (D.node i).row v = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (D.pos j).le (hv j))).mp (D.total v) i (Finset.mem_univ _)
    exact (mul_eq_zero.mp h).resolve_left (D.pos i).ne'
  refine kernel H (natDegree_numeratorPoly_le _) (Loss.compact_zero
    (Loss.det_degree H.degree (natDegree_numeratorPoly_le v)) ?_)
  apply D.vanish H ((compactScalarPolynomial_degree_le _ _).trans (Nat.sub_le n 1))
  intro i
  rw [eval_compactScalarPolynomial]
  have hh := hz i
  rw [Node.row, (D.node i).eval] at hh
  exact (mul_eq_zero.mp hh).resolve_left (D.node i).ne

/-- In particular every additional contact is in the span of the listed rows. -/
theorem all_zero (H : Weak K b) {v : RowSpace n}
    (hv : ∀ i, rowDot (D.node i).row v = 0) (R : Node K b) : rowDot R.row v = 0 := by
  obtain ⟨c, hc⟩ := D.line H (fun i ↦ (hv i).ge)
  have he : v = c • vec n b := by
    funext i
    rw [← coeff_numeratorPoly v i, hc, coeff_mul_C]
    exact mul_comm _ _
  change rowDot R.row v = 0
  rw [he]
  simp only [rowDot, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
  exact mul_eq_zero_of_right c R.zero

end Balance
end

end SPR.General.Essential
