import SPR.General.FixedFactor.Alternation
import SPR.General.Marginals.Strict
import SPR.General.Loss.Capacity

/-!
# Every critical box is repaired at cost at most n

Multiply the four physical compact spectra. Interior contacts cost two
degrees in at least one spectrum. An endpoint contact costs one degree
in each spectrum. The same bound allows coincident corners.
-/

namespace SPR.General.FixedFactor

open Polynomial Set WideBoxes Regular Essential
open Loss (spectrum spectrum_eval spectrum_degree)

noncomputable section

variable {n m : ℕ} {K : RawBox n} {a b g : ℝ[X]}

private theorem nonzero (H : Weak K b) (ha : K.Contains a) : spectrum n a b ≠ 0 := by
  intro hz
  obtain ⟨p, hp, r, hr, he⟩ := K.projective_of_contains ha
  have ht := Loss.compact_zero (pairingSpectrum_degree_le n a b) hz
  apply pairingSpectrum_ne_zero hp.1 hp.2.1 (K.stable_iff_projective.mp H.stable _ hp)
    H.degree H.ne
  let x : Fin (n + 1) → ℝ := fun i ↦ i.val
  have hx : Function.Injective x := fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx ?_ ?_
  · intro i
    have hu : 0 ≤ x i := Nat.cast_nonneg _
    have hh := pairingSpectrum_eval_frequency ha.1.le H.degree (Real.sqrt (x i))
    rw [ht, eval_zero, he, RawBox.pairing_scale] at hh
    rw [← Real.sq_sqrt hu, pairingSpectrum_eval_frequency hp.2.1.le H.degree]
    exact (mul_eq_zero.mp hh.symm).resolve_left hr.ne'
  · rw [Fintype.card_fin]
    exact (pairingSpectrum_degree_le _ _ _).trans_lt (Nat.lt_succ_self _)

private def allFour (K : RawBox n) (b : ℝ[X]) : ℝ[X] :=
  ∏ i : Fin 4, spectrum n (K.corner i) b

private theorem ends (H : Weak K b) (R : Node K b) (hx : R.x = 0 ∨ R.x = 1) :
    (X - C R.x) ^ 2 ∣ allFour K b := by
  have hh (i : Fin 4) : X - C R.x ∣ spectrum n (K.corner i) b := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot, spectrum_eval H.degree]
    have hz := R.zero
    rcases hx with hx | hx
    · rw [hx, rowDot_compactRow_zero] at hz ⊢
      have he := (mul_eq_zero.mp hz).resolve_right (K.coeff_pos R.mem 0).ne'
      exact mul_eq_zero_of_left he _
    · rw [hx, rowDot_compactRow_one R.mem.1.le] at hz
      rw [hx, rowDot_compactRow_one (K.corner_contains i).1.le]
      have he := (mul_eq_zero.mp hz).resolve_right (K.coeff_pos R.mem (Fin.last n)).ne'
      exact mul_eq_zero_of_left he _
  unfold allFour
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, sq]
  exact mul_dvd_mul (hh 0) (dvd_mul_of_dvd_left (hh (Fin.succ 0)) _)

private theorem square (H : Weak K b) (R : Node K b) :
    (X - C R.x) ^ 2 ∣ allFour K b := by
  rcases R.unit.1.eq_or_lt with h | hl
  · exact ends H R (Or.inl h.symm)
  rcases R.unit.2.eq_or_lt with h | hu
  · exact ends H R (Or.inr h)
  obtain ⟨w, hw, he⟩ := Loss.positive_frequency ⟨hl, hu⟩
  obtain ⟨i, hi, hj⟩ := RawBox.quadrant b hw
  have hz := (H.pair _ (K.corner_contains i) w).antisymm
    ((K.corner_minimizes R.mem hw hi hj).trans_eq (R.physical H he))
  let F (j : Fin 4) := spectrum n (K.corner j) b
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem F (Finset.mem_univ i))
  apply Loss.interior_square _ (show R.x ∈ Ioo (0 : ℝ) 1 from ⟨hl, hu⟩)
  · unfold F
    rw [spectrum_eval H.degree, ← he, rowDot_at_frequency (K.corner_contains i).1.le,
      numeratorPoly_eq_of_degree H.degree, ← hz, zero_div]
  · intro y hy
    unfold F
    rw [spectrum_eval H.degree]
    exact nonnegative H (K.corner_contains i) hy

/-- Applies to any selection of distinct coordinates, with no sign condition. -/
theorem capacity (H : Weak K b) (R : Fin m → Node K b)
    (hinj : Function.Injective (fun i ↦ (R i).x)) : m ≤ 2 * n := by
  have hn : allFour K b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonzero H (K.corner_contains i)
  have hd : (allFour K b).natDegree ≤ 4 * n := by
    unfold allFour
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 4, n := Finset.sum_le_sum fun i _ ↦ spectrum_degree _ _ _
      _ = _ := by simp
  have h := (natDegree_le_of_dvd (Loss.marked_dvd hinj (fun i ↦ square H (R i))) hn).trans hd
  rw [Loss.marked_degree, Fintype.card_fin] at h
  omega

/-- There is no restriction on the locations of the stable roots. -/
theorem sufficient (H : Weak K b) (hg : IsHurwitz g) (hd : n ≤ g.natDegree) :
    Solved K g := by
  by_contra hf
  obtain ⟨R, _, hs, _⟩ := (failure_iff H hg).mp hf
  have := capacity H R hs.injective
  omega

end

end SPR.General.FixedFactor
