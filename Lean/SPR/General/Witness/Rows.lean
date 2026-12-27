import SPR.General.Witness.Separation
import SPR.General.Witness.OpenAxis

/-!
# A finite alternative for existence on a prescribed set of powers

The row at a rational frequency and one of four corners is linear in
the numerator. A nonnegative sum which is strictly negative in every
column excludes any solution, since its coefficients would be nonnegative.
Conversely one can obtain such tests on a box with exactly the same
moving powers as any failed box.
-/

namespace SPR.General.Witness

open Polynomial WideBoxes Set

variable {n k : ℕ} {K : RawBox n}

noncomputable section

/-- A physical corner of two arbitrary endpoint lists. -/
def source (l u : RowSpace n) (i : Fin 4) : ℝ[X] :=
  polynomial fun j ↦ if 0 ≤ rotatedSign i j then l j else u j

/-- The j-th column of a test at one positive rational frequency. -/
def entry (l u : RowSpace n) (i : Fin 4) (q : ℚ) (j : Fin (n + 1)) : ℝ :=
  moment (source l u i) q j

/-- Strict negativity of all columns with specified real weights. -/
def Negative (l u : RowSpace n) (v : Fin k → Fin 4) (q : Fin k → ℚ) (w : Fin k → ℝ) :
    Prop := ∀ j, (∑ i, w i * entry l u (v i) (q i) j) < 0

private def tests (K : RawBox n) : Set (RowSpace n) :=
  {r | ∃ i : Fin 4, ∃ q : ℚ, 0 < q ∧ r = entry K.lower K.upper i q}

private theorem action (i : Fin 4) (q : ℚ) (b : RowSpace n) :
    rowDot (entry K.lower K.upper i q) b =
      Segment.pairing (K.corner i) (numeratorPoly b) q := by
  rw [pairing_eq_sum_moments _ _ (natDegree_numeratorPoly_le b)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [coeff_numeratorPoly, mul_comm]
    rfl

/-- Exclusion of all weak directions yields a certificate using at most
n+1 tests at positive rational frequencies and nonnegative real weights. -/
theorem finite_tests (hK : K.NegativeTests) :
    ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (v : Fin k → Fin 4) (q : Fin k → ℚ) (w : Fin k → ℝ),
      (∀ i, 0 < q i) ∧ (∀ i, 0 ≤ w i) ∧ Negative K.lower K.upper v q w := by
  have hf (b : RowSpace n) (hb : b ≠ 0) : ∃ r ∈ tests K, rowDot r b < 0 := by
    have hn : numeratorPoly b ≠ 0 := by
      intro he
      apply hb
      funext i
      rw [← coeff_numeratorPoly b i, he, coeff_zero]
      rfl
    obtain ⟨a, ha, w, hw⟩ := hK _ hn (natDegree_numeratorPoly_le b)
    obtain ⟨i, q, hq, hh⟩ := RawBox.rational_corner ha hw
    exact ⟨_, ⟨i, q, hq, rfl⟩, (action i q b).trans_lt hh⟩
  obtain ⟨k, hk, r, w, hr, hw, hneg⟩ := short_negative hf
  change ∀ j, ∃ i : Fin 4, ∃ q : ℚ, 0 < q ∧ r j = entry K.lower K.upper i q at hr
  choose v q hq he using hr
  refine ⟨k, hk, v, q, w, hq, hw, fun j ↦ ?_⟩
  simpa only [Finset.sum_apply, he, Pi.smul_apply, smul_eq_mul] using hneg j

/-- One certificate excludes the full problem on this very box.
There is no need for a strict margin on each single test row. -/
theorem Negative.excludes {v : Fin k → Fin 4} {q : Fin k → ℚ} {w : Fin k → ℝ}
    (h : Negative K.lower K.upper v q w) (hw : ∀ i, 0 ≤ w i) (hs : K.Stable) :
    ¬ K.Solved := by
  rintro ⟨b, hd, hb⟩
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hc := RawBox.zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by intro he; simp [he] at hc
  obtain ⟨p, hp, _⟩ := K.projective_of_contains ha
  have hnn := Pole.coeff_nonneg hp.1 hp.2.1 (K.stable_iff_projective.mp hs p hp)
    hd hne ((K.ratio_iff_projective b).mp hb _ hp)
  let A (i : Fin k) (j : Fin (n + 1)) := entry K.lower K.upper (v i) (q i) j
  have hlt : (∑ j : Fin (n + 1), b.coeff j * ∑ i, w i * A i j) < 0 := by
    apply Finset.sum_neg' (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn _) (h j).le)
    exact ⟨0, Finset.mem_univ _, mul_neg_of_pos_of_neg hc (h 0)⟩
  apply hlt.not_ge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have hm := K.corner_contains (v i)
  have hh := (Segment.frequencySPR_iff_pairing_pos (hs _ hm)).mp (hb _ hm) (q i)
  rw [pairing_eq_sum_moments _ _ hd.le] at hh
  have hh' := mul_nonneg (hw i) hh.le
  rw [Finset.mul_sum] at hh'
  refine hh'.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [mul_left_comm]
  rfl

end

end SPR.General.Witness
