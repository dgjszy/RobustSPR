import SPR.General.Marginals.Envelope

/-!
# One scalar beyond the normalized intervals

Among independent positive boxes with specified normalized marginals,
the ratio of leading endpoints determines the exact normalized family.
The family decreases with this ratio.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K J : RawBox n} {p : ℝ[X]}

noncomputable section

/-- Dimensionless ratio of the leading endpoints. -/
def spread (K : RawBox n) : ℝ := K.upper (Fin.last n) / K.lower (Fin.last n)

theorem spread_one_le (K : RawBox n) : 1 ≤ K.spread :=
  (one_le_div (K.positive _)).mpr (K.ordered _)

theorem spread_tighten {r : ℝ} (h : K.Admissible r) :
    (K.tighten r h).spread = r * K.spread := by
  simp [spread, tighten, mul_div_assoc]

theorem lower_pos (K : RawBox n) (i : Fin n) : 0 < K.envelope.lower i :=
  div_pos (K.positive _) ((K.positive _).trans_le (K.ordered _))

theorem spread_times_lower (K : RawBox n) (i : Fin n) :
    K.spread * K.envelope.lower i = K.lower i.castSucc / K.lower (Fin.last n) := by
  have hd := K.positive (Fin.last n)
  have hu := hd.trans_le (K.ordered _)
  simp only [spread, envelope]
  field_simp

private theorem cross (K : RawBox n) (p : ℝ[X]) (i j : Fin n) :
    K.spread * K.envelope.lower i * p.coeff j ≤ K.envelope.upper j * p.coeff i ↔
    K.lower i.castSucc * p.coeff j ≤ K.upper j.castSucc * p.coeff i := by
  have hd := K.positive (Fin.last n)
  rw [spread_times_lower]
  simp only [envelope, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]

/-- Marginal bounds plus this one number recover the simultaneous constraints. -/
theorem projective_spread : K.Projective p ↔ K.envelope.Contains p ∧
    ∀ i j : Fin n,
      K.spread * K.envelope.lower i * p.coeff j ≤ K.envelope.upper j * p.coeff i := by
  constructor
  · intro hp
    exact ⟨envelope_mem hp, fun i j ↦ (K.cross p i j).mpr (hp.2.2.2 i.castSucc j.castSucc)⟩
  rintro ⟨⟨hm, hd, h⟩, hc⟩
  have ht : p.coeff n = 1 := by rw [← hd, coeff_natDegree, hm.leadingCoeff]
  have hu := K.positive (Fin.last n)
  refine ⟨hm, hd, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp [ht]
    | cast j => exact (K.lower_pos j).trans_le (h j).1
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa [ht] using K.ordered (Fin.last n)
      | cast l =>
        have hh := (le_div_iff₀ hu).mp (h l).2
        simpa [ht, mul_comm] using hh
    | cast k =>
      induction j using Fin.lastCases with
      | last =>
        have hh := (div_le_iff₀ (hu.trans_le (K.ordered _))).mp (h k).1
        simpa [ht, mul_comm] using hh
      | cast l => exact (K.cross p k l).mp (hc k l)

/-- At fixed marginals, increasing the leading spread shrinks the family. -/
theorem projective_antitone (he : K.envelope = J.envelope) (hs : K.spread ≤ J.spread)
    (hp : J.Projective p) : K.Projective p := by
  obtain ⟨hm, hc⟩ := projective_spread.mp hp
  rw [projective_spread, he]
  refine ⟨hm, fun i j ↦ le_trans ?_ (hc i j)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (J.lower_pos i).le)
    (hp.2.2.1 j.castSucc).le

theorem solved_of_spread (he : K.envelope = J.envelope) (hs : K.spread ≤ J.spread)
    (hk : K.Solved) : J.Solved := by
  obtain ⟨b, hd, hb⟩ := hk
  exact ⟨b, hd, (J.ratio_iff_projective b).mpr fun p hp ↦
    (K.ratio_iff_projective b).mp hb p (projective_antitone he hs hp)⟩

end

end SPR.General.WideBoxes.RawBox
