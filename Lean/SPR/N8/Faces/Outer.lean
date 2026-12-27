import SPR.N8.Faces.Coverage

/-!
# A failed weak subbox must contain the outer endpoints

Every selected positive row minimizes the pairing on the larger
box as well. Its axes are nonzero, so it picks the ordinary vertex
of that box. This remains true for a singleton coefficient interval.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K J : Box 8} (W : Witness J) (hs : K.Stable)
  (hsub : ∀ a, J.Contains a → K.Contains a)
  (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a (numeratorPoly W.cert.weak) w)

include hs hsub hw

theorem outer_row (i : Fin W.chart.rows) :
    W.rows.denominator (W.chart.rowIndex i) =
      parityCorner K (W.chart.side W.left W.right true i)
        (W.chart.side W.left W.right false i) := by
  let j := W.chart.rowIndex i
  have hm := W.actual.mem i
  have ht := (W.rows.physical _ hm).1
  obtain ⟨hF,hG,_,he,ho⟩ := W.rows.corner_axes W.stable W.failed W.cert hm
  have hc := pairing_of_contact_height (f := numeratorPoly W.cert.weak) he ho
  simp only [mul_comm (oddAxis (numeratorPoly W.cert.weak)), sub_self, eval_zero, mul_zero] at hc
  have hv := eq_contactVertex_of_active_axes hs (hsub _ (W.rows.member j)) hw ht.ne' hc hF hG
  rw [contactVertex_eq_parityCorner K _ ht hF hG] at hv
  have ha := (W.rows.phase_cells W.stable W.failed W.cert W.phase hm).1.trig_signs
  have ⟨h₁,h₂⟩ := axis_values_of_phase ht (W.phase.value _)
  have signed {x y : ℝ} (hp : 0 < x) : decide (x*y < 0) = decide (y < 0) := by
    have h : x*y < 0 ↔ y < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_right h hp.le,mul_neg_of_pos_of_neg hp⟩
    simp [h]
  rw [h₁,h₂,signed (W.phase.amplitude_pos ht),signed (div_pos (W.phase.amplitude_pos ht) ht),
    ha.1,ha.2,W.actual.cells] at hv
  exact hv

theorem outer_endpoint (j : Fin 8) (v : Bool) :
    ∃ a : ℝ[X], J.Contains a ∧ a.coeff j = if v then K.upper j else K.lower j := by
  let q := (j.val/2 % 2 == 0)
  let s := if v then q else !q
  obtain ⟨i,hi⟩ := W.covers (decide (j.val % 2 = 0)) s
  refine ⟨_,W.rows.member (W.chart.rowIndex i),?_⟩
  rw [W.outer_row hs hsub hw,parityCorner_coeff]
  have he : (if j.val % 2 = 0 then W.chart.side W.left W.right true i
      else W.chart.side W.left W.right false i) = s := by
    split <;> rename_i h <;> simpa [h] using hi
  rw [he]
  change (if (s == q) then _ else _) = _
  cases v <;> simp [s]

/-- Every coefficient endpoint must agree. -/
theorem outer_eq (hl : K.lower ≤ J.lower) (hu : J.upper ≤ K.upper) : J = K := by
  have hlo : J.lower = K.lower := by
    funext j
    obtain ⟨a,ha,he⟩ := W.outer_endpoint hs hsub hw j false
    exact le_antisymm ((ha.2.2 j).1.trans_eq he) (hl j)
  have hup : J.upper = K.upper := by
    funext j
    obtain ⟨a,ha,he⟩ := W.outer_endpoint hs hsub hw j true
    exact le_antisymm (hu j) (he.symm.trans_le (ha.2.2 j).2)
  cases J
  cases K
  congr

end
end SPR.N8.Witness
