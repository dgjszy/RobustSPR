import SPR.N7.Raw.Positions

/-!
# Cubic width identities and values at the odd roots

A moving leading coefficient contributes to degree three of the odd
width. The reference alone has leading coefficient one. The physical
upper corner contributes its own positive sixth coefficient to the
four interpolation values.
-/

namespace SPR.N7.Raw

open Polynomial General General.Regular General.RadiusBound

noncomputable section

variable (D : Diagram 7)

theorem odd_width_degree : (spanPoly D.K true).natDegree ≤ 3 :=
  (natDegree_sub_le ..).trans
    (max_le (edge_odd_degree D.K true) (edge_odd_degree D.K false))

theorem gap_odd (t : ℝ) (ht : 0 ≤ t) :
    (D.spec true true).eval t = (D.spec true false).eval t +
      (referenceQuartic ((refRoots D).odd 0) ((refRoots D).odd 1)
        ((refRoots D).odd 2)).eval t *
      (spanPoly D.K true).eval t := by
  have he : D.ref.coeff 7 = 1 :=
    (congrArg D.ref.coeff D.data.exact_degree.symm).trans D.monic
  rw [D.spec_eval _ _ _ ht, D.spec_eval _ _ _ ht, odd_triple (refRoots D), he,
    referenceQuartic, spanPoly, map_one, one_mul, eval_mul, eval_X, eval_sub]
  ring

theorem gap_even (t : ℝ) (ht : 0 ≤ t) :
    (D.spec true true).eval t = (D.spec false true).eval t +
      (evenAxis D.ref).eval t * (spanPoly D.K false).eval t := by
  rw [D.spec_eval _ _ _ ht, D.spec_eval _ _ _ ht, spanPoly, eval_sub]
  ring

theorem upper_eval (t : ℝ) (ht : 0 ≤ t) :
    (D.spec true true).eval t =
      (evenAxis D.ref).eval t * (evenAxis (vertex D.K true true)).eval t +
      t * (oddAxis D.ref).eval t * (oddAxis (vertex D.K true true)).eval t := by
  rw [vertex_even, vertex_odd, D.spec_eval _ _ _ ht]

theorem mixed_eval (t : ℝ) (ht : 0 ≤ t) :
    (D.spec false true).eval t =
      (evenAxis D.ref).eval t * (edge D.K false false).eval t +
      t * (oddAxis D.ref).eval t * (oddAxis (vertex D.K true true)).eval t := by
  rw [vertex_odd, D.spec_eval _ _ _ ht]

/-- The reference's middle odd root precedes the last upper even root. -/
theorem late_gate (H : Positions D) : (refRoots D).odd 1 < (roots D true true).even 2 := by
  let R := refRoots D
  let F := roots D true true
  have hx : 0 < (evenAxis D.ref).eval (R.odd 1) :=
    middle_odd_eval_even_pos R.toAxisRoots (D.data.positive (by decide)) (even_triple R)
  have ht := R.odd_pos 1
  have hq := lt_of_le_of_ne (D.spec_nonneg true true _ ht.le)
    fun h ↦ (D.spec_off ht h.symm).2.1 (R.root_odd 1)
  rw [upper_eval D _ ht.le, R.root_odd 1, mul_zero, zero_mul, add_zero] at hq
  have hp := pos_of_mul_pos_right hq hx.le
  rw [even_triple F, eval_mul, eval_C, sourceTriple_eval] at hp
  have h₂ : F.even 1 < R.odd 1 := H.fv.trans
    (H.vr.trans (R.even_before_odd 1 1 (by decide)))
  have h₁ : F.even 0 < R.odd 1 := (F.even_order (by decide : (0 : Fin 3) < 1)).trans h₂
  have h := pos_of_mul_pos_right hp (F.positive (by decide)).le
  exact sub_pos.mp (pos_of_mul_pos_right h
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂)).le)

/-- At zero and the three reference odd roots only the even product remains. -/
theorem readings (i : Fin 4) :
    let R := refRoots D
    let F := roots D true true
    let t := (![0, R.odd 0, R.odd 1, R.odd 2] : Fin 4 → ℝ) i
    (D.spec true true).eval t =
      (C (D.ref.coeff 6 * (vertex D.K true true).coeff 6) *
        sourceTriple (R.even 0) (R.even 1) (R.even 2)).eval t *
      (sourceTriple (F.even 0) (F.even 1) (F.even 2)).eval t := by
  intro R F t
  have hp : 0 ≤ t := by
    fin_cases i
    · exact le_rfl
    · exact (R.odd_pos 0).le
    · exact (R.odd_pos 1).le
    · exact (R.odd_pos 2).le
  have hz : t * (oddAxis D.ref).eval t = 0 := by
    fin_cases i
    · exact zero_mul _
    · exact mul_eq_zero_of_right _ (R.root_odd 0)
    · exact mul_eq_zero_of_right _ (R.root_odd 1)
    · exact mul_eq_zero_of_right _ (R.root_odd 2)
  rw [upper_eval D _ hp, hz, zero_mul, add_zero, even_triple R, even_triple F]
  simp only [eval_mul, eval_C]
  ring

end
end SPR.N7.Raw
