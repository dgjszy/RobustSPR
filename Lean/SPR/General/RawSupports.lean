import SPR.General.Leading

/-!
# Exact positions for boxes with a free or fixed leading interval

In an open stable neighbourhood one may introduce any specified additional
widths independently. After forgetting the positions the attainable counts
therefore form a final interval. With the leader frozen, monic and raw
failure coincide without changing any of the lower positions.
-/

namespace SPR.General

open Polynomial WideBoxes Set

variable {n : ℕ}

namespace WideBoxes.RawBox

/-- Normalization is continuous on the box. The maximum gives a continuous
extension to all coefficient vectors for the compactness argument. -/
noncomputable def chart (l : ℝ) (x : RowSpace n) (j : Fin n) : ℝ :=
  x j.castSucc / max l (x (Fin.last n))

private theorem continuous_chart {l : ℝ} (hl : 0 < l) :
    Continuous (chart (n := n) l) := by
  apply continuous_pi
  intro j
  exact (continuous_apply j.castSucc).div
    (continuous_const.max (continuous_apply _)) (fun _ ↦ (hl.trans_le (le_max_left ..)).ne')

theorem stable_iff_chart (K : RawBox n) :
    K.Stable ↔ ∀ x ∈ Icc K.lower K.upper,
      IsHurwitz (monicPoly (chart (K.lower (Fin.last n)) x)) := by
  rw [K.stable_iff_projective]
  have he (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = n) {r : ℝ} (hr : 0 < r)
      (ha : K.Contains (C r * p)) :
      monicPoly (chart (K.lower (Fin.last n))
        (fun i : Fin (n + 1) ↦ (C r * p).coeff i)) = p := by
    have ht : p.coeff (Fin.last n) = 1 := by
      change p.coeff n = 1
      rw [← hd, coeff_natDegree, hm.leadingCoeff]
    have hlast := (ha.2 (Fin.last n)).1
    have hh : chart (K.lower (Fin.last n)) (fun i : Fin (n + 1) ↦ (C r * p).coeff i) =
        (fun i : Fin n ↦ p.coeff i) := by
      funext i
      rw [chart, max_eq_right hlast, coeff_C_mul, coeff_C_mul, ht, mul_one]
      exact mul_div_cancel_left₀ _ hr.ne'
    rw [hh]
    exact (eq_monicPoly_of_monic hm hd).symm
  constructor
  · intro h x hx
    have ha := K.contains_polynomial x (fun i ↦ ⟨hx.1 i, hx.2 i⟩)
    obtain ⟨p, hp, r, hr, hEq⟩ := K.projective_of_contains ha
    have hm := he p hp.1 hp.2.1 hr (hEq ▸ ha)
    rw [← hEq] at hm
    simp only [polynomial_coeff] at hm
    rw [hm]
    exact h p hp
  · intro h p hp
    obtain ⟨hm, hd, r, hr, ha⟩ := (K.projective_iff p).mp hp
    rw [← he p hm hd hr ha]
    exact h _ ⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩

/-- A single strictly positive enlargement works for all coordinates,
including the leading power. -/
theorem upper_room (K : RawBox n) (hs : K.Stable) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : RowSpace n, K.lower ≤ x → (∀ i, x i ≤ K.upper i + δ) →
      IsHurwitz (monicPoly (chart (K.lower (Fin.last n)) x)) := by
  have hop := (isOpen_hurwitz_coefficients n).preimage
    (continuous_chart (K.positive (Fin.last n)))
  have hc : IsCompact (Icc K.lower K.upper) := isCompact_Icc
  obtain ⟨r, hr, hnear⟩ := hc.exists_thickening_subset_open
    hop (fun x hx ↦ K.stable_iff_chart.mp hs x hx)
  refine ⟨r/2, half_pos hr, fun x hl hu ↦ hnear (Metric.mem_thickening_iff.mpr ?_)⟩
  let y : RowSpace n := fun i ↦ min (x i) (K.upper i)
  have hy : y ∈ Icc K.lower K.upper :=
    ⟨fun i ↦ le_min (hl i) (K.ordered i), fun _ ↦ min_le_right ..⟩
  refine ⟨y, hy, lt_of_le_of_lt ((dist_pi_le_iff (half_pos hr).le).mpr ?_) (half_lt_self hr)⟩
  intro i
  rw [Real.dist_eq, abs_le]
  dsimp [y]
  rcases le_total (x i) (K.upper i) with hi | hi
  · rw [min_eq_left hi]
    constructor <;> linarith
  · rw [min_eq_right hi]
    constructor <;> linarith [hu i]

end WideBoxes.RawBox

/-- Existence of a failed raw box is upward closed in the support. -/
theorem RawFailsAt.mono {S T : Finset (Fin (n + 1))} (h : RawFailsAt S) (hst : S ⊆ T) :
    RawFailsAt T := by
  obtain ⟨K, hs, hp, hf⟩ := h
  obtain ⟨δ, hδ, hroom⟩ := K.upper_room hs
  let J : RawBox n := {
    lower := K.lower
    upper := fun i ↦ if i ∈ T then K.upper i + δ else K.upper i
    positive := K.positive
    ordered := fun i ↦ by split <;> linarith [K.ordered i] }
  refine ⟨J, J.stable_iff_chart.mpr ?_, ?_, ?_⟩
  · intro x hx
    apply hroom x hx.1
    intro i
    have hi := hx.2 i
    simp only [J] at hi
    split_ifs at hi <;> linarith
  · intro i
    by_cases hi : i ∈ T
    · have hw : K.lower i < K.upper i + δ := by linarith [K.ordered i]
      simp [J, hi, hw]
    · have hS : i ∉ S := fun h ↦ hi (hst h)
      simp [J, hi, hp i, hS]
  · rintro ⟨b, hd, hb⟩
    apply hf
    refine ⟨b, hd, fun a ha ↦ hb a ⟨ha.1, fun i ↦ ⟨(ha.2 i).1, ?_⟩⟩⟩
    simp only [J]
    split <;> linarith [(ha.2 i).2]

theorem RawFailsAt.count {S : Finset (Fin (n + 1))} (h : RawFailsAt S) {k : ℕ}
    (hl : S.card ≤ k) (hu : k ≤ n + 1) :
    ∃ T : Finset (Fin (n + 1)), T.card = k ∧ RawFailsAt T := by
  obtain ⟨T, ht, _, he⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hl (by simpa using hu)
  exact ⟨T, he, h.mono ht⟩

@[simp] theorem mem_lifted_support {S : Finset (Fin n)} (i : Fin n) :
    i.castSucc ∈ S.map Fin.castSuccEmb ↔ i ∈ S := by
  simp [Finset.mem_map]

@[simp] theorem last_not_in_support (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := by
  simp [Finset.mem_map, Fin.castSucc_ne_last]

/-- At a frozen leading power no additional freedom or obstruction is introduced. -/
theorem failsAt_iff_fixed (S : Finset (Fin n)) :
    FailsAt S ↔ RawFailsAt (S.map Fin.castSuccEmb) := by
  constructor
  · rintro ⟨K, hs, ht, hf⟩
    have hl (i : Fin n) : 0 < K.lower i := by
      have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
      rw [← coeff_monicPoly K.lower i]
      exact Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num)
        _ (ha.2.1.symm ▸ i.isLt.le)
    let B : RawBox n := {
      lower := Fin.snoc K.lower (1 : ℝ)
      upper := Fin.snoc K.upper (1 : ℝ)
      positive := by
        intro i
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simpa using hl j
      ordered := by
        intro i
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simpa using K.ordered j }
    have he (a : ℝ[X]) : B.Contains a ↔ K.Contains a := by
      constructor
      · rintro ⟨hd, h⟩
        refine ⟨?_, hd, fun i ↦ by simpa [B] using h i.castSucc⟩
        have h₀ := h (Fin.last n)
        unfold Monic leadingCoeff
        rw [hd]
        simp only [B, Fin.snoc_last, Fin.val_last] at h₀
        exact h₀.2.antisymm h₀.1
      · rintro ⟨hm, hd, h⟩
        refine ⟨hd, fun i ↦ ?_⟩
        induction i using Fin.lastCases with
        | last =>
          have ht : a.coeff n = 1 := by rw [← hd, coeff_natDegree, hm.leadingCoeff]
          simp [B, ht]
        | cast j => simpa [B] using h j
    refine ⟨B, fun a ha ↦ hs _ ((he a).mp ha), ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp [B]
      | cast j => simp [B, ht j]
    · rintro ⟨b, hd, hb⟩
      exact hf ⟨b, hd, fun a ha ↦ hb a ((he a).mpr ha)⟩
  · rintro ⟨B, hs, ht, hf⟩
    have he : B.upper (Fin.last n) = B.lower (Fin.last n) :=
      le_antisymm (le_of_not_gt (fun h ↦ last_not_in_support S ((ht _).mp h))) (B.ordered _)
    refine ⟨B.fixedScale, fun a ha ↦ B.stable_iff_projective.mp hs a
      ((B.projective_fixed he a).mpr ha), ?_, ?_⟩
    · intro i
      simp only [RawBox.fixedScale, div_lt_div_iff_of_pos_right (B.positive _), ht,
        mem_lifted_support]
    · rintro ⟨b, hd, hb⟩
      exact hf ⟨b, hd, (B.ratio_iff_projective b).mpr
        (fun a ha ↦ hb a ((B.projective_fixed he a).mp ha))⟩

end SPR.General
