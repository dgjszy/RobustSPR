import SPR.General.WideBoxes.Definitions

/-!
# Exact monic image of a positive independent coefficient box

A common positive multiplier, including the leading coordinate, expresses
membership. Eliminating it gives all pairwise linear inequalities. The
multiplier does not change the sign of the transfer ratio or the roots.
Consequently each fixed numerator works on exactly the same frequencies
before and after normalization. No coordinatewise widening is involved.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} (K : RawBox n)

/-- The monic image, with the shared multiplier eliminated. Index n participates
in the pairwise conditions with normalized coefficient equal to one. -/
def Projective (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ (∀ i : Fin (n+1), 0 < p.coeff i) ∧
    ∀ i j : Fin (n+1), K.lower i * p.coeff j ≤ K.upper j * p.coeff i

/-- A single positive radial coordinate realizes all of the intervals simultaneously. -/
theorem projective_iff (p : ℝ[X]) :
    K.Projective p ↔ p.Monic ∧ p.natDegree = n ∧
      ∃ r : ℝ, 0 < r ∧ K.Contains (C r * p) := by
  constructor
  · rintro ⟨hm, hd, hp, h⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (n+1) ↦ K.lower i / p.coeff i) Finset.univ_nonempty
    let r := K.lower k / p.coeff k
    have hr : 0 < r := div_pos (K.positive k) (hp k)
    refine ⟨hm, hd, r, hr, (natDegree_C_mul hr.ne').trans hd, ?_⟩
    intro j
    rw [coeff_C_mul]
    refine ⟨(div_le_iff₀ (hp j)).mp (hk j (Finset.mem_univ j)), ?_⟩
    rw [show r = K.lower k / p.coeff k from rfl, div_mul_eq_mul_div]
    exact (div_le_iff₀ (hp k)).mpr (h k j)
  · rintro ⟨hm, hd, r, hr, _, h⟩
    simp only [coeff_C_mul] at h
    have hp (i : Fin (n+1)) : 0 < p.coeff i :=
      pos_of_mul_pos_right ((K.positive i).trans_le (h i).1) hr.le
    refine ⟨hm, hd, hp, fun i j ↦ ?_⟩
    calc
      K.lower i * p.coeff j ≤ r * p.coeff i * p.coeff j :=
        mul_le_mul_of_nonneg_right (h i).1 (hp j).le
      _ = r * p.coeff j * p.coeff i := by ring
      _ ≤ K.upper j * p.coeff i := mul_le_mul_of_nonneg_right (h j).2 (hp i).le

/-- Each original member maps to the exact projective slice. -/
theorem projective_of_contains {a : ℝ[X]} (ha : K.Contains a) :
    ∃ p, K.Projective p ∧ ∃ r : ℝ, 0 < r ∧ a = C r * p := by
  have hl : 0 < a.leadingCoeff := by
    rw [leadingCoeff, ha.1]
    exact (K.positive (Fin.last n)).trans_le (ha.2 (Fin.last n)).1
  let p := C a.leadingCoeff⁻¹ * a
  have eq : a = C a.leadingCoeff * p := by
    unfold p
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl.ne', C_1, one_mul]
  refine ⟨p, (K.projective_iff p).mpr ?_, _, hl, eq⟩
  refine ⟨?_, (natDegree_C_mul (inv_ne_zero hl.ne')).trans ha.1, _, hl, eq ▸ ha⟩
  unfold p Monic
  rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl.ne']

private theorem scale_hurwitz (p : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    IsHurwitz (C r * p) ↔ IsHurwitz p := by
  have hz : (algebraMap ℝ ℂ) r ≠ 0 := by
    rw [Complex.coe_algebraMap]
    exact_mod_cast hr.ne'
  simp only [IsHurwitz, IsRoot, Polynomial.map_mul, map_C, eval_mul, eval_C,
    mul_eq_zero, hz, false_or]

private theorem scale_ratio (p b : ℝ[X]) (w : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < ratioRe (C r * p) b w ↔ 0 < ratioRe p b w := by
  unfold ratioRe
  simp only [eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (r : ℂ),
    div_mul_eq_div_div, Complex.div_ofReal_re]
  exact div_pos_iff_of_pos_right hr

/-- Strict stability passes in both directions on the exact image. -/
theorem stable_iff_projective :
    K.Stable ↔ ∀ p, K.Projective p → IsHurwitz p := by
  constructor
  · intro hs p hp
    obtain ⟨_, _, r, hr, ha⟩ := (K.projective_iff p).mp hp
    exact (scale_hurwitz p hr).mp (hs _ ha)
  · intro hs a ha
    obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
    exact (scale_hurwitz p hr).mpr (hs p hp)

/-- The numerator is unchanged, including its degree and the quantifier over all frequencies. -/
theorem ratio_iff_projective (b : ℝ[X]) :
    (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ↔
      ∀ p, K.Projective p → ∀ w : ℝ, 0 < ratioRe p b w := by
  constructor
  · intro hs p hp w
    obtain ⟨_, _, r, hr, ha⟩ := (K.projective_iff p).mp hp
    exact (scale_ratio p b w hr).mp (hs _ ha w)
  · intro hs a ha w
    obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
    exact (scale_ratio p b w hr).mpr (hs p hp w)

/-- Independent monic box obtained by dividing all lower coordinates by
the lower endpoint of the leading interval. Used when that interval is fixed. -/
noncomputable def fixedScale : Box n where
  lower i := K.lower i.castSucc / K.lower (Fin.last n)
  upper i := K.upper i.castSucc / K.lower (Fin.last n)
  ordered i := div_le_div_of_nonneg_right (K.ordered i.castSucc) (K.positive _).le

/-- A fixed positive leader makes the exact image an ordinary monic box. -/
theorem projective_fixed (h : K.upper (Fin.last n) = K.lower (Fin.last n)) (p : ℝ[X]) :
    K.Projective p ↔ K.fixedScale.Contains p := by
  rw [projective_iff]
  have ht (hm : p.Monic) (hd : p.natDegree = n) : p.coeff (Fin.last n) = 1 := by
    change p.coeff n = 1
    rw [← hd, coeff_natDegree, hm.leadingCoeff]
  have hl := K.positive (Fin.last n)
  constructor
  · rintro ⟨hm, hd, r, _, _, hr⟩
    have hk := hr (Fin.last n)
    rw [coeff_C_mul, ht hm hd, mul_one, h] at hk
    have eq := le_antisymm hk.2 hk.1
    subst r
    refine ⟨hm, hd, fun j ↦ ?_⟩
    have hj := hr j.castSucc
    rw [coeff_C_mul, mul_comm] at hj
    exact ⟨(div_le_iff₀ hl).mpr hj.1, (le_div_iff₀ hl).mpr hj.2⟩
  · rintro ⟨hm, hd, hr⟩
    refine ⟨hm, hd, _, hl, (natDegree_C_mul hl.ne').trans hd, ?_⟩
    intro j
    rw [coeff_C_mul]
    induction j using Fin.lastCases with
    | last => rw [ht hm hd, mul_one, h]; exact ⟨le_rfl, le_rfl⟩
    | cast j =>
      rw [mul_comm]
      exact ⟨(div_le_iff₀ hl).mp (hr j).1, (le_div_iff₀ hl).mp (hr j).2⟩

/-- Application of a monic theorem with no enlargement when the leader is fixed. -/
theorem synthesis_of_fixed (h : K.upper (Fin.last n) = K.lower (Fin.last n))
    (hs : K.Stable) (hp : P n) :
    ∃ b : ℝ[X], b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  have hst : K.fixedScale.Stable := fun p hmem ↦
    K.stable_iff_projective.mp hs p ((K.projective_fixed h p).mpr hmem)
  obtain ⟨b, hd, hb⟩ := hp K.fixedScale hst
  exact ⟨b, hd, (K.ratio_iff_projective b).mpr
    (fun p hmem ↦ hb p ((K.projective_fixed h p).mp hmem))⟩

end SPR.General.WideBoxes.RawBox
