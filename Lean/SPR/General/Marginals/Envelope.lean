import SPR.General.Witness.Critical

/-!
# The independent monic envelope and the remaining common ratio

For a raw box we first compute all monic coordinate projections exactly.
Increasing the leading upper endpoint and all lower-power lower endpoints
by the same factor leaves these projections unchanged. The exact image
shrinks under this operation.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {K : RawBox n}

noncomputable section

/-- The independent intervals obtained by projecting the normalized family
to each lower power separately. -/
def envelope (K : RawBox n) : Box n where
  lower i := K.lower i.castSucc / K.upper (Fin.last n)
  upper i := K.upper i.castSucc / K.lower (Fin.last n)
  ordered i := (div_le_div_of_nonneg_left (K.positive i.castSucc).le
    (K.positive _) (K.ordered _)).trans (div_le_div_of_nonneg_right
      (K.ordered i.castSucc) (K.positive _).le)

theorem envelope_mem {p : ℝ[X]} (h : K.Projective p) : K.envelope.Contains p := by
  have ht : p.coeff (Fin.last n) = 1 := by
    change p.coeff n = 1
    rw [← h.2.1, coeff_natDegree, h.1.leadingCoeff]
  refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  have hl := h.2.2.2 i.castSucc (Fin.last n)
  have hu := h.2.2.2 (Fin.last n) i.castSucc
  rw [ht, mul_one] at hl hu
  have hp := K.positive (Fin.last n)
  exact ⟨(div_le_iff₀ (hp.trans_le (K.ordered _))).mpr (by rwa [mul_comm _ (K.upper _)]),
    (le_div_iff₀ hp).mpr (by rwa [mul_comm _ (K.lower _)])⟩

/-- Both bounding vectors themselves occur. Mixed extreme coordinates
need not occur together. -/
theorem envelope_extremes (K : RawBox n) :
    K.Projective (monicPoly K.envelope.lower) ∧
    K.Projective (monicPoly K.envelope.upper) := by
  have aux (q : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
      (ht : K.lower (Fin.last n) ≤ r ∧ r ≤ K.upper (Fin.last n))
      (hq : ∀ i : Fin n, K.lower i.castSucc ≤ r * q i ∧ r * q i ≤ K.upper i.castSucc) :
      K.Projective (monicPoly q) := by
    obtain ⟨hm, hd⟩ := monicPoly_degree q
    refine (K.projective_iff _).mpr ⟨hm, hd, r, hr,
      (natDegree_C_mul hr.ne').trans hd, fun j ↦ ?_⟩
    rw [coeff_C_mul]
    induction j using Fin.lastCases with
    | last =>
      have he : (monicPoly q).coeff n = 1 := by
        simpa only [leadingCoeff, hd] using hm.leadingCoeff
      simpa only [Fin.val_last, he, mul_one] using ht
    | cast i =>
      rw [Fin.val_castSucc, coeff_monicPoly]
      exact hq i
  have hl := K.positive (Fin.last n)
  have hu := hl.trans_le (K.ordered _)
  constructor
  · apply aux _ _ hu ⟨K.ordered _, le_rfl⟩
    intro i
    simpa [envelope, mul_div_cancel₀ _ hu.ne'] using K.ordered i.castSucc
  · apply aux _ _ hl ⟨le_rfl, K.ordered _⟩
    intro i
    simpa [envelope, mul_div_cancel₀ _ hl.ne'] using K.ordered i.castSucc

theorem envelope_fixed (h : K.upper (Fin.last n) = K.lower (Fin.last n)) :
    K.envelope = K.fixedScale := by
  simp [envelope, fixedScale, h]

/-- All lower powers have enough slack to raise their lower endpoints
by r while also raising the leading upper endpoint. -/
structure Admissible (K : RawBox n) (r : ℝ) : Prop where
  one : 1 ≤ r
  below : ∀ i, i ≠ Fin.last n → r * K.lower i < K.upper i

variable {r : ℝ}

theorem Admissible.pos (h : K.Admissible r) : 0 < r := zero_lt_one.trans_le h.one

/-- A change of correlation leaving the entire monic envelope fixed. -/
def tighten (K : RawBox n) (r : ℝ) (h : K.Admissible r) : RawBox n where
  lower i := if i = Fin.last n then K.lower i else r * K.lower i
  upper i := if i = Fin.last n then r * K.upper i else K.upper i
  positive i := by
    split
    · exact K.positive i
    · exact mul_pos h.pos (K.positive _)
  ordered i := by
    by_cases hi : i = Fin.last n
    · rw [if_pos hi, if_pos hi]
      exact (K.ordered i).trans
        (le_mul_of_one_le_left ((K.positive i).trans_le (K.ordered i)).le h.one)
    · rw [if_neg hi, if_neg hi]
      exact (h.below i hi).le

@[simp] theorem tighten_one (h : K.Admissible 1) : K.tighten 1 h = K := by
  simp [tighten]

theorem tighten_full (h : K.Admissible r) (hr : 1 < r) (i : Fin (n + 1)) :
    (K.tighten r h).lower i < (K.tighten r h).upper i := by
  by_cases hi : i = Fin.last n
  · simp only [tighten, if_pos hi]
    exact (K.ordered _).trans_lt
      (lt_mul_of_one_lt_left ((K.positive _).trans_le (K.ordered _)) hr)
  · simpa only [tighten, if_neg hi] using h.below i hi

theorem envelope_tighten (h : K.Admissible r) :
    (K.tighten r h).envelope = K.envelope := by
  have he (i : Fin n) : r * K.lower i.castSucc / (r * K.upper (Fin.last n)) =
      K.lower i.castSucc / K.upper (Fin.last n) := mul_div_mul_left _ _ h.pos.ne'
  simp [envelope, tighten, Fin.castSucc_ne_last, he]

/-- Exact containment of the correlated images, independently of stability. -/
theorem projective_tighten (h : K.Admissible r) {p : ℝ[X]}
    (hp : (K.tighten r h).Projective p) : K.Projective p := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun i j ↦ ?_⟩
  have he := hp.2.2.2 i j
  by_cases hi : i = Fin.last n
  · by_cases hj : j = Fin.last n
    · subst i j
      exact mul_le_mul_of_nonneg_right (K.ordered _) (hp.2.2.1 _).le
    · simpa only [tighten, if_pos hi, if_neg hj] using he
  · by_cases hj : j = Fin.last n
    · simp only [tighten, if_neg hi, if_pos hj, mul_assoc] at he
      exact le_of_mul_le_mul_left he h.pos
    · simp only [tighten, if_neg hi, if_neg hj] at he
      exact (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (K.positive i).le h.one) (hp.2.2.1 j).le).trans he

theorem stable_tighten (hs : K.Stable) (h : K.Admissible r) : (K.tighten r h).Stable :=
  (stable_iff_projective _).mpr fun p hp ↦
    K.stable_iff_projective.mp hs p (projective_tighten h hp)

theorem solved_tighten (hk : K.Solved) (h : K.Admissible r) : (K.tighten r h).Solved := by
  obtain ⟨b, hd, hb⟩ := hk
  exact ⟨b, hd, (ratio_iff_projective _ b).mpr fun p hp ↦
    (K.ratio_iff_projective b).mp hb p (projective_tighten h hp)⟩

end

end SPR.General.WideBoxes.RawBox
