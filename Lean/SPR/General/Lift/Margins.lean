import SPR.General.Success.RawRows

/-!
# Uniform margins for the two auxiliary problems

We compactify the high pairing directly. Its top coefficient vanishes
because only the numerator has degree n+1. For the low pairing both
polynomials may have that degree, but the constant term vanishes.
After division by the squared frequency both expressions have degree
at most n and depend continuously on all original coefficients.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {K : RawBox n}

noncomputable section

/-- Homogeneous pairing, starting at either coefficient zero or one. -/
private def weighted (n k : ℕ) (a b : ℝ[X]) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), pairingCoeff a b (i+k) * u^i * (1-u)^(n-i)

private theorem weighted_eval (n k : ℕ) (a b : ℝ[X]) (w : ℝ) :
    weighted n k a b (w^2 / (1+w^2)) =
      (∑ i ∈ Finset.range (n+1), pairingCoeff a b (i+k) * (w^2)^i) / (1+w^2)^n := by
  have h : (1+w^2 : ℝ) ≠ 0 := by positivity
  have hsub : 1-w^2/(1+w^2) = 1/(1+w^2) := by field_simp; ring
  rw [weighted, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hsub, div_pow, div_pow, one_pow, mul_assoc, div_mul_div_comm, mul_one, mul_div_assoc,
    ← pow_add, Nat.add_sub_of_le hle]

private theorem high_weight {a f : ℝ[X]} (ha : a.natDegree ≤ n) (hf : f.natDegree ≤ n + 1)
    (w : ℝ) : weighted n 0 a f (w^2 / (1+w^2)) =
      Segment.pairing a f w / (1+w^2)^n := by
  have hz : pairingCoeff a f (n+1) = 0 := by
    have hd := natDegree_mul_le (p := f) (q := a.comp (-X))
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one] at hd
    unfold pairingCoeff
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [weighted_eval, pairing_sum (ha.trans (Nat.le_succ _)) hf, Finset.sum_range_succ
    (f := fun i ↦ pairingCoeff a f i * (w^2)^i) (n+1), hz, zero_mul, add_zero]
  simp

private theorem low_weight {a g : ℝ[X]} (ha : a.natDegree ≤ n) (hg : g.natDegree ≤ n + 1)
    (w : ℝ) : w^2 * weighted n 1 (X * a) g (w^2 / (1+w^2)) =
      Segment.pairing (X * a) g w / (1+w^2)^n := by
  have hd : (X * a).natDegree ≤ n + 1 :=
    (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)
  have hz : pairingCoeff (X * a) g 0 = 0 := by simp [pairingCoeff_sum]
  rw [weighted_eval, pairing_sum hd hg, Finset.sum_range_succ'
    (f := fun i ↦ pairingCoeff (X * a) g i * (w^2)^i) (n+1), hz]
  simp only [zero_mul, add_zero, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem continuous_weight (T : RowSpace n → ℝ[X])
    (ht : ∀ i, Continuous (fun v ↦ (T v).coeff i)) (k : ℕ) (b : ℝ[X]) :
    Continuous (fun y : RowSpace n × ℝ ↦ weighted n k (T y.1) b y.2) := by
  simp only [weighted, pairingCoeff_sum]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hc : Continuous (fun y : RowSpace n × ℝ ↦
      ∑ j ∈ Finset.range (2*(i+k)+1), (-1 : ℝ)^(i+k+j) *
        b.coeff (2*(i+k)-j) * (T y.1).coeff j) := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact continuous_const.mul ((ht j).comp continuous_fst)
  exact (hc.mul (continuous_snd.pow _)).mul ((continuous_const.sub continuous_snd).pow _)

private theorem continuous_shift_coeff (i : ℕ) :
    Continuous (fun v : RowSpace n ↦ (X * numeratorPoly v).coeff i) := by
  cases i with
  | zero => simp only [mul_coeff_zero, coeff_X_zero, zero_mul]; exact continuous_const
  | succ j =>
    simp only [coeff_X_mul]
    exact continuous_coeff j

/-- Uniform small perturbations in any two fixed higher-order directions. -/
theorem two_margins {b : ℝ[X]} (hd : b.natDegree = n) (ht : 0 < b.coeff n)
    (hs : K.Stable) (hb : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w)
    {f g : ℝ[X]} (hf : f.natDegree ≤ n + 1) (hg : g.natDegree ≤ n + 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, K.Contains a → ∀ w : ℝ,
      0 < Segment.pairing a b w + δ * Segment.pairing a f w ∧
      (w ≠ 0 → 0 < w^2 * Segment.pairing a b w + δ * Segment.pairing (X*a) g w) := by
  let v : RowSpace n := fun i ↦ b.coeff i
  let D := Icc K.lower K.upper ×ˢ Icc (0 : ℝ) 1
  let B (x : RowSpace n × ℝ) := rowDot (compactRow (numeratorPoly x.1) x.2) v
  let H (x : RowSpace n × ℝ) := weighted n 0 (numeratorPoly x.1) f x.2
  let L (x : RowSpace n × ℝ) := weighted n 1 (X * numeratorPoly x.1) g x.2
  have hB : Continuous B :=
    (rowFunctional v).continuous_of_finiteDimensional.comp (continuous_row n)
  have hH : Continuous H := continuous_weight _ continuous_coeff _ _
  have hL : Continuous L := continuous_weight _ continuous_shift_coeff _ _
  let good (y : ℝ × (RowSpace n × ℝ)) :=
    0 < B y.2 + y.1 * H y.2 ∧ 0 < B y.2 + y.1 * L y.2
  have ho : IsOpen {y | good y} := by
    change IsOpen ({y : ℝ × (RowSpace n × ℝ) | 0 < B y.2 + y.1 * H y.2} ∩
      {y | 0 < B y.2 + y.1 * L y.2})
    apply IsOpen.inter
    · exact isOpen_lt continuous_const
        ((hB.comp continuous_snd).add (continuous_fst.mul (hH.comp continuous_snd)))
    · exact isOpen_lt continuous_const
        ((hB.comp continuous_snd).add (continuous_fst.mul (hL.comp continuous_snd)))
  have hop := isOpen_universal_compact (p := good)
    (show IsCompact D from isCompact_Icc.prod isCompact_Icc) ho
  have hv : numeratorPoly v = b := numeratorPoly_eq_of_degree hd.le
  have h0 : ∀ x ∈ D, good (0,x) := by
    rintro ⟨q,u⟩ ⟨hq,hu⟩
    have ha : K.Contains (numeratorPoly q) :=
      K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    simp only [good, B, zero_mul, add_zero, and_self]
    change u ∈ Icc (0 : ℝ) 1 at hu
    rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · obtain ⟨w,rfl⟩ := finite_compactification_surj hu.1 hu'
      rw [rowDot_at_frequency ha.1.le, hv]
      exact div_pos ((Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mp (hb _ ha) w)
        (by positivity)
    · rw [hu', rowDot_compactRow_one ha.1.le]
      exact mul_pos ht (K.coeff_pos ha (Fin.last n))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop 0 h0
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hmem : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact half_lt_self hr
  refine ⟨δ, hδ, fun a ha w ↦ ?_⟩
  let x := w^2/(1+w^2)
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold x; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have h := hball hmem (fun i ↦ a.coeff i, x)
    ⟨⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩, hx⟩
  simp only [good, B, L, H, x, numeratorPoly_eq_of_degree ha.1.le,
    rowDot_at_frequency ha.1.le, hv, high_weight ha.1.le hf] at h
  have hp : 0 < (1+w^2)^n := by positivity
  constructor
  · rw [← div_pos_iff_of_pos_right hp, add_div, mul_div_assoc]
    exact h.1
  · intro hw
    have hl := mul_pos (sq_pos_of_ne_zero hw) h.2
    rw [mul_add, mul_left_comm _ δ, low_weight ha.1.le hg, ← mul_div_assoc,
      ← mul_div_assoc, ← add_div] at hl
    exact (div_pos_iff_of_pos_right hp).mp hl

/-- For a degree n+1 direction it suffices to be strict at nonzero
frequencies. An actual source repairs zero without spoiling the tail.
The perturbation is chosen uniformly on the compact bad set, which
excludes both endpoints. -/
theorem repair_high {b c : ℝ[X]} (hd : b.natDegree ≤ n + 1) (hc : K.Contains c)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w)
    (hp : ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < Segment.pairing a b w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, K.Contains a → ∀ w : ℝ,
      0 < Segment.pairing a (b + C δ * c) w := by
  let D := Icc K.lower K.upper ×ˢ Icc (0 : ℝ) 1
  let v : RowSpace n := fun i ↦ c.coeff i
  have hv : numeratorPoly v = c := numeratorPoly_eq_of_degree hc.1.le
  let B (x : RowSpace n × ℝ) := weighted n 0 (numeratorPoly x.1) b x.2
  let G (x : RowSpace n × ℝ) := rowDot (compactRow (numeratorPoly x.1) x.2) v
  have hB : Continuous B := continuous_weight _ continuous_coeff _ _
  have hG : Continuous G :=
    (rowFunctional v).continuous_of_finiteDimensional.comp (continuous_row n)
  let bad := D ∩ {x | G x ≤ 0}
  have hbad : IsCompact bad :=
    (show IsCompact D from isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le hG continuous_const)
  have ho : IsOpen {δ : ℝ | ∀ x ∈ bad, 0 < B x + δ * G x} :=
    isOpen_universal_compact hbad
      (p := fun y : ℝ × (RowSpace n × ℝ) ↦ 0 < B y.2 + y.1 * G y.2)
      (isOpen_lt continuous_const
        ((hB.comp continuous_snd).add (continuous_fst.mul (hG.comp continuous_snd))))
  have h0 : ∀ x ∈ bad, 0 < B x + 0 * G x := by
    rintro ⟨q,u⟩ ⟨⟨hq,hu⟩,hgu⟩
    have ha : K.Contains (numeratorPoly q) :=
      K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    change u ∈ Icc (0 : ℝ) 1 at hu
    change rowDot (compactRow (numeratorPoly q) u) v ≤ 0 at hgu
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, rowDot_compactRow_zero] at hgu
      exact (hgu.not_gt (mul_pos (K.coeff_pos hc 0) (K.coeff_pos ha 0))).elim
    rcases lt_or_eq_of_le hu.2 with h' | h'
    · obtain ⟨w, hw', rfl⟩ := Loss.physical_point ⟨h, h'⟩
      simp only [B, zero_mul, add_zero, high_weight ha.1.le hd]
      exact div_pos (hp _ ha w (sq_pos_iff.mp hw')) (by positivity)
    · rw [h', rowDot_compactRow_one ha.1.le] at hgu
      exact (hgu.not_gt (mul_pos (K.coeff_pos hc (Fin.last n))
        (K.coeff_pos ha (Fin.last n)))).elim
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hmem : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact half_lt_self hr
  refine ⟨δ, hδ, fun a ha w ↦ ?_⟩
  have he : Segment.pairing a (b + C δ * c) w =
      Segment.pairing a b w + δ * Segment.pairing a c w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  rw [he]
  by_cases hl : 0 < Segment.pairing a c w
  · exact add_pos_of_nonneg_of_pos (hw _ ha w) (mul_pos hδ hl)
  let x : RowSpace n × ℝ := (fun i ↦ a.coeff i, w^2/(1+w^2))
  have hpos : 0 < (1+w^2)^n := by positivity
  have hgx : G x = Segment.pairing a c w / (1+w^2)^n := by
    simp only [G, x, numeratorPoly_eq_of_degree ha.1.le, rowDot_at_frequency ha.1.le, hv]
  have hx : x ∈ bad := by
    refine ⟨⟨⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩, ?_⟩, ?_⟩
    · exact ⟨by unfold x; dsimp; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    · exact hgx.trans_le (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hl) hpos.le)
  have ht := hball hmem x hx
  rw [hgx] at ht
  simp only [B, x, numeratorPoly_eq_of_degree ha.1.le, high_weight ha.1.le hd,
    ← mul_div_assoc, ← add_div] at ht
  exact (div_pos_iff_of_pos_right hpos).mp ht

end
end SPR.General.WideBoxes.RawBox
