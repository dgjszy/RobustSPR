import SPR.N8.Obstruction.StrictCorner

/-!
# Exact finite tests on a specified weakly feasible box

The cut list here is the direct list on the *given* box, including
all twenty-two positive-first cases. The seventeen repeated cases belong
only to the unrestricted existence reduction. A positive rescaling of
the reference changes heights inversely and keeps every physical position.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {f : ℝ[X]} {k : PhaseChart} {p q : ℕ}

/-- Transport a physical grid to any positive multiple of the reference. -/
def AlternatingRows.rescale (R : AlternatingRows K f k p q) {c : ℝ} (hc : 0 < c) :
    AlternatingRows K (f * C c) k p q where
  x := R.x
  h i := R.h i / c
  ordered := R.ordered
  pos := R.pos
  sign i := by
    have h := R.sign i
    cases hu : !(k.up i) <;> rw [hu] at h
    · exact div_pos h hc
    · exact div_neg_of_neg_of_pos h hc
  even i := by
    have ho : oddAxis (f * C c) = oddAxis f * C c := by
      ext j
      rw [coeff_oddAxis,coeff_mul_C,coeff_mul_C,coeff_oddAxis,mul_assoc]
    rw [R.even i,ho,eval_mul,eval_C,← mul_assoc,mul_assoc _ c,mul_div_cancel₀ _ hc.ne']
  odd i := by
    have he : evenAxis (f * C c) = evenAxis f * C c := by
      ext j
      rw [coeff_evenAxis,coeff_mul_C,coeff_mul_C,coeff_evenAxis,mul_assoc]
    rw [R.odd i,he,eval_mul,eval_C,mul_assoc,mul_div_cancel₀ _ hc.ne']

/-- A finite test using the same weak polynomial. No spectral positivity or
universal absence of a solution is encoded in the selected data. -/
def DirectTest (K : Box 8) (f : ℝ[X]) (k : PhaseChart) (p q : ℕ) : Prop :=
  k.offset = 0 ∧ (p,q) ∈ Origin.finite k ∧
    f.natDegree + k.dropTop = 8 ∧ 0 < f.coeff 7 ∧ Nonempty (AlternatingRows K f k p q)

theorem direct_test_of_failure (hs : K.Stable) (hf : ¬ K.HasSPR)
    (hn : f ≠ 0) (hd : f.natDegree ≤ 8) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ∃ k p q, DirectTest K f k p q := by
  obtain ⟨W,_⟩ := witness_of_weak hs hf hn hd hw
  obtain ⟨c,hc,he⟩ := weak_ray hs hf W.cert hn hd hw
  subst f
  refine ⟨W.chart,W.left,W.right,W.offset_zero,W.mem_origin,?_,?_,⟨W.alternating.rescale hc⟩⟩
  · rw [natDegree_mul_C hc.ne']
    exact W.degree
  · rw [coeff_mul_C]
    exact mul_pos (weakReference_coeff_seven_one_pos hs hf W.cert).1 hc

/-- The direct test is sufficient even without assuming the reference
is a weak solution. -/
theorem DirectTest.failed (h : DirectTest K f k p q) (hs : K.Stable) : ¬ K.HasSPR := by
  obtain ⟨ho,_,hd,hp,⟨R⟩⟩ := h
  have hb : f.natDegree ≤ 8 := Nat.le_of_add_right_le hd.le
  cases k
  · exact R.regular hs hb (Or.inl rfl)
  · exact R.regular hs hb (Or.inr rfl)
  · change f.natDegree + 1 = 8 at hd
    exact R.infinity hs hb (coeff_eq_zero_of_natDegree_lt (by omega)) hp
  · contradiction
  · contradiction

/-- A lower-degree weak solution needs just one strictly covered corner. -/
theorem hasSPR_of_proper_strict_corner (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree < 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    {e o : Bool} (h : StrictCorner K f e o) : K.HasSPR := by
  by_contra hf
  exact hd.ne (forced_square hs hf hn hd.le hw h).1

end
end SPR.N8
