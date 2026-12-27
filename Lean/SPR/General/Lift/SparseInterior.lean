import SPR.General.Lift.Interior
import SPR.General.Lift.Reversal
import SPR.General.WeakAxisRoots
import SPR.General.Success.Bounds

/-!
# Interior tests with prescribed frozen coordinates

At a nonzero frequency two opposite parities give two independent directions
of variation. Thus a nonnegative functional vanishing at an interior source
must be zero. Apply this observation both to the numerator value and to its
derivative. The latter rules out an imaginary-axis zero by the boundary
multiplicity bound in the right half-plane.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Complex

variable {n : ℕ} {K J : RawBox n}

/-- Every moving coefficient has room at both ends in the outer box. -/
structure Inside (K J : RawBox n) : Prop where
  bounds : ∀ i, J.lower i ≤ K.lower i ∧ K.upper i ≤ J.upper i
  room : ∀ i, K.lower i < K.upper i → J.lower i < K.lower i ∧ K.upper i < J.upper i

theorem Inside.mem (h : K.Inside J) {a : ℝ[X]} (ha : K.Contains a) : J.Contains a :=
  ⟨ha.1, fun i ↦ ⟨(h.bounds i).1.trans (ha.2 i).1, (ha.2 i).2.trans (h.bounds i).2⟩⟩

/-- Trim an unrestricted stable enlargement back to the prescribed support. -/
theorem sparse_outer (hs : K.Stable) :
    ∃ J : RawBox n, J.Stable ∧ K.Inside J ∧
      ∀ i, J.lower i < J.upper i ↔ K.lower i < K.upper i := by
  obtain ⟨B, hb, hr⟩ := K.outer hs
  let J : RawBox n := {
    lower := fun i ↦ if K.lower i < K.upper i then B.lower i else K.lower i
    upper := fun i ↦ if K.lower i < K.upper i then B.upper i else K.upper i
    positive := by intro i; split; exacts [B.positive i, K.positive i]
    ordered := by intro i; split; exacts [B.ordered i, K.ordered i] }
  have h (i) := (hr i).1.trans_le ((K.ordered i).trans (hr i).2.le)
  refine ⟨J, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    apply hb a
    refine ⟨ha.1, fun i ↦ ?_⟩
    have hi := ha.2 i
    by_cases he : K.lower i < K.upper i
    · simpa [J, he] using hi
    · simp only [J, if_neg he] at hi
      exact ⟨(hr i).1.le.trans hi.1, hi.2.trans (hr i).2.le⟩
  · intro i
    by_cases he : K.lower i < K.upper i
    · simpa [J, he] using And.intro (hr i).1.le (hr i).2.le
    · simp [J, he]
  · intro i he
    simpa [J, he] using hr i
  · intro i
    by_cases he : K.lower i < K.upper i <;> simp [J, he, h i]

theorem replace_power (x : RowSpace n) (i : Fin (n + 1)) (r : ℝ) (z : ℂ) :
    Segment.value (polynomial (Function.update x i r)) z -
      Segment.value (polynomial x) z = ((r - x i : ℝ) : ℂ) * z ^ (i : ℕ) := by
  simp only [Segment.value, polynomial, eval₂_finsetSum, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X, Complex.coe_algebraMap, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [sub_mul]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

private theorem Inside.vanishing_component (h : K.Inside J) {a : ℝ[X]} (ha : K.Contains a)
    (i : Fin (n + 1)) (hi : K.lower i < K.upper i) (D z : ℂ)
    (hn : ∀ q, J.Contains q → 0 ≤ (D * star (Segment.value q z)).re)
    (hz : (D * star (Segment.value a z)).re = 0) :
    (D * star (z ^ (i : ℕ))).re = 0 := by
  let x : RowSpace n := fun j ↦ a.coeff j
  have hx : polynomial x = a := numeratorPoly_eq_of_degree ha.1.le
  have hc (r : ℝ) (hr : J.lower i ≤ r ∧ r ≤ J.upper i) :
      0 ≤ (r - x i) * (D * star (z ^ (i : ℕ))).re := by
    have hp : J.Contains (polynomial (Function.update x i r)) := by
      apply J.contains_polynomial
      intro j
      by_cases hj : j = i
      · subst j
        simpa using hr
      · simpa [Function.update_of_ne hj, x] using (h.mem ha).2 j
    have hv := replace_power x i r z
    rw [hx] at hv
    have hs := hn _ hp
    rw [sub_eq_iff_eq_add.mp hv, star_add, mul_add, Complex.add_re, hz, add_zero, star_mul,
      show star ((r - x i : ℝ) : ℂ) = ((r - x i : ℝ) : ℂ) from Complex.conj_ofReal _,
      ← mul_assoc, mul_comm _ ((r - x i : ℝ) : ℂ), Complex.re_ofReal_mul] at hs
    exact hs
  have hlo : J.lower i < x i := (h.room i hi).1.trans_le (ha.2 i).1
  have hhi : x i < J.upper i := (ha.2 i).2.trans_lt (h.room i hi).2
  exact le_antisymm
    (le_of_not_gt fun hpos ↦
      (mul_neg_of_neg_of_pos (sub_neg.mpr hlo) hpos).not_ge (hc _ ⟨le_rfl, J.ordered i⟩))
    (nonneg_of_mul_nonneg_right (hc _ ⟨J.ordered i, le_rfl⟩) (sub_pos.mpr hhi))

/-- Both real directions vary at every nonzero frequency. -/
def Mixed (K : RawBox n) : Prop :=
  (∃ i : Fin (n + 1), (i : ℕ) % 2 = 0 ∧ K.lower i < K.upper i) ∧
  (∃ i : Fin (n + 1), (i : ℕ) % 2 = 1 ∧ K.lower i < K.upper i)

private theorem Inside.vanishing (h : K.Inside J) (hm : K.Mixed)
    {a : ℝ[X]} (ha : K.Contains a) {w : ℝ} (hw : w ≠ 0) (D : ℂ)
    (hpos : ∀ q, J.Contains q → 0 ≤ (D * star (Segment.value q (axis w))).re)
    (hz : (D * star (Segment.value a (axis w))).re = 0) : D = 0 := by
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := hm
  have h₁ := h.vanishing_component ha i hi' D _ hpos hz
  have h₂ := h.vanishing_component ha j hj' D _ hpos hz
  have hne (d : ℕ) := pow_ne_zero d (neg_ne_zero.mpr (pow_ne_zero 2 hw))
  rw [axis_pow_even hi] at h₁
  rw [axis_pow_odd hj] at h₂
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, Complex.neg_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add,
    mul_neg, neg_mul, one_mul, zero_sub, neg_neg] at h₁ h₂
  exact Complex.ext ((mul_eq_zero.mp h₁).resolve_right (hne _))
    ((mul_eq_zero.mp h₂).resolve_right (mul_ne_zero (hne _) hw))

theorem stationary {a b : ℝ[X]} {w : ℝ} (hb : Segment.value b (axis w) = 0)
    (hp : ∀ t, 0 ≤ Segment.pairing a b t) :
    ((b.map Complex.ofRealHom).derivative.eval (axis w) * I *
      star (Segment.value a (axis w))).re = 0 := by
  let A := a.map Complex.ofRealHom
  let B := b.map Complex.ofRealHom
  have hval (p : ℝ[X]) (t : ℝ) :
      (p.map Complex.ofRealHom).eval (axis t) = Segment.value p (axis t) :=
    eval_map Complex.ofRealHom (axis t)
  have hB : B.eval (axis w) = 0 := (hval b w).trans hb
  have hD := (eval_axis_hasDerivAt B w).mul (eval_axis_hasDerivAt A w).star
  have hRe := reCLM.hasFDerivAt.comp_hasDerivAt w hD
  have hd : HasDerivAt (fun t ↦ Segment.pairing a b t)
      ((B.derivative.eval (axis w) * I * star (A.eval (axis w))).re) w := by
    change HasDerivAt (fun t ↦ (Segment.value b (axis t) *
      star (Segment.value a (axis t))).re) _ w
    simp only [reCLM_apply, hB, zero_mul, add_zero] at hRe
    simpa only [A, B, hval] using! hRe
  have hmin : IsLocalMin (Segment.pairing a b) w := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
    intro t _
    change Segment.pairing a b w ≤ Segment.pairing a b t
    have hz : Segment.pairing a b w = 0 := by
      change (Segment.value b (axis w) * star (Segment.value a (axis w))).re = 0
      simp [hb]
    rw [hz]
    exact hp t
  simpa only [A, hval] using hmin.hasDerivAt_eq_zero hd

/-- A weak direction with one extra degree on the sparse outer box
is strict at every nonzero frequency if both parities vary inside. -/
theorem Inside.strict_mixed (h : K.Inside J) (hs : K.Stable) (hm : K.Mixed)
    {b : ℝ[X]} (hb : b ≠ 0) (hd : b.natDegree ≤ n + 1)
    (ht : 0 ≤ b.coeff (n + 1)) (hw : ∀ a, J.Contains a → ∀ w, 0 ≤ Segment.pairing a b w)
    {a : ℝ[X]} (ha : K.Contains a) {w : ℝ} (hne : w ≠ 0) :
    0 < Segment.pairing a b w := by
  refine (hw _ (h.mem ha) w).lt_of_ne ?_
  intro hz
  have hzero := h.vanishing hm ha hne (Segment.value b (axis w))
    (fun q hq ↦ hw q hq w) hz.symm
  let B := b.map Complex.ofRealHom
  have hD := h.vanishing hm ha hne (B.derivative.eval (axis w) * I)
    (fun q hq ↦ (stationary hzero (hw q hq)).ge) (stationary hzero (hw _ (h.mem ha)))
  have hd0 := (mul_eq_zero.mp hD).resolve_right I_ne_zero
  have hbB : B ≠ 0 := (Polynomial.map_ne_zero_iff ofReal_injective).mpr hb
  have haA : (a.map Complex.ofRealHom).eval (axis w) ≠ 0 := by
    rw [eval_map]
    exact Segment.value_ne_zero (hs a ha) (by simp [axis])
  have hM := rootMultiplicity_le_one_of_positive_ratio hbB (by simp [axis]) haA
    (fun z hh ↦ by simpa only [B, eval_map] using!
      high_interior hs ha hb hd ht (hw _ (h.mem ha)) hh)
  have hR : B.IsRoot (axis w) := by simpa [IsRoot, B, eval_map] using! hzero
  exact hM.not_gt ((one_lt_rootMultiplicity_iff_isRoot hbB).mpr ⟨hR, hd0⟩)

/-- The mixed parity hypothesis follows in particular from failure. -/
theorem Inside.strict (h : K.Inside J) (hs : K.Stable) (hf : ¬ K.Solved)
    (hn : 1 ≤ n) {b : ℝ[X]} (hb : b ≠ 0) (hd : b.natDegree ≤ n + 1)
    (ht : 0 ≤ b.coeff (n + 1)) (hw : ∀ a, J.Contains a → ∀ w, 0 ≤ Segment.pairing a b w)
    {a : ℝ[X]} (ha : K.Contains a) {w : ℝ} (hne : w ≠ 0) :
    0 < Segment.pairing a b w :=
  h.strict_mixed hs (both_parities hn hs hf) hb hd ht hw ha hne

end SPR.General.WideBoxes.RawBox
