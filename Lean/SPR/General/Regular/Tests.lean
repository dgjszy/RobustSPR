import SPR.General.Regular.Ends
import SPR.General.Witness.Finite

/-!
# The physical finite rows at a full-degree critical point

Use the given coefficient box throughout. Nonpositive columns must
all be zero and every positive weight must occur at a contact. For
every polynomial of degree below n the signed scalar evaluation sum
is zero. A strict higher direction gives a positive sum at degree n.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes RadiusBound

variable {n k : ℕ} {K : RawBox n} {b h : ℝ[X]}

/-- A weak numerator with both endpoints forced by the two relaxations. -/
structure Full (K : RawBox n) (b h : ℝ[X]) extends Weak K b where
  exact_degree : b.natDegree = n
  hurwitz : IsHurwitz b
  high : Higher K h

namespace Full

theorem of_both (H : Weak K b) (D : Higher K h) {l : ℝ[X]} (E : Higher K.flip l) :
    Full K b h := ⟨H, H.full D, H.hurwitz (H.origin E), D⟩

theorem positive (H : Full K b h) {j : ℕ} (hj : j ≤ n) : 0 < b.coeff j :=
  Hurwitz.hurwitz_coeff_pos H.hurwitz H.toWeak.lead.1 j (H.exact_degree ▸ hj)

theorem lift (H : Full K b h) {P : ℝ[X]} (hd : P.natDegree ≤ n - 1) :
    ∃ f : ℝ[X], f.natDegree ≤ n ∧ Loss.det b f = P := by
  have hc := isCoprime_axes_of_hurwitz_factor (show 0 ≤ 1 by decide)
    (show b = X ^ 0 * b by simp) H.hurwitz
  exact Loss.lift_det H.order H.degree (H.positive (Nat.sub_le n 1)).ne' hc hd

theorem det_bound (H : Full K b h) : (Loss.det b h).natDegree ≤ n := by
  simpa using Loss.det_degree (H.degree.trans (Nat.le_succ _)) H.high.degree.le

theorem det_top (H : Full K b h) : 0 < (Loss.det b h).coeff n := by
  have ht := Loss.det_top (Nat.succ_pos n) (H.degree.trans (Nat.le_succ _)) H.high.degree.le
  have hzero := coeff_eq_zero_of_natDegree_lt (H.degree.trans_lt (Nat.lt_succ_self n))
  have hp : 0 < h.coeff (n + 1) := by
    rw [← H.high.degree, coeff_natDegree]
    exact H.high.top
  simpa only [Nat.add_sub_cancel, hzero, zero_mul, sub_zero] using
    (show 0 < (Loss.det b h).coeff (n + 1 - 1) by
      rw [ht, hzero, zero_mul, sub_zero]
      exact mul_pos (H.positive (by omega)) hp)

end Full

/-- The actual source satisfies a signed orthogonality condition. -/
structure Contact (K : RawBox n) (b a : ℝ[X]) (w l : ℝ) : Prop where
  mem : K.Contains a
  pos : 0 < w
  height : l ≠ 0
  even : (evenAxis a).eval (w^2) = -(w^2) * (oddAxis b).eval (w^2) * l
  odd : (oddAxis a).eval (w^2) = (evenAxis b).eval (w^2) * l

theorem Contact.test {a : ℝ[X]} {w l : ℝ} (R : Contact K b a w l) (f : ℝ[X]) :
    Segment.pairing a f w = w^2 * l * (Loss.det b f).eval (w^2) :=
  pairing_of_contact_height R.even R.odd

theorem Contact.zero {a : ℝ[X]} {w l : ℝ} (R : Contact K b a w l) :
    Segment.pairing a b w = 0 := by simp [R.test, Loss.det, mul_comm]

theorem Weak.axes {a : ℝ[X]} {w : ℝ} (H : Weak K b) (ha : K.Contains a)
    (hw : 0 < w) (hz : Segment.pairing a b w = 0) :
    (evenAxis b).eval (w^2) ≠ 0 ∧ (oddAxis b).eval (w^2) ≠ 0 := by
  have hn := H.order
  have ht := (coeff_eq_zero_of_natDegree_lt (H.degree.trans_lt (Nat.lt_succ_self _))).symm.le
  exact RawBox.active_axes H.stable (by omega) H.failed H.pair ha hw.ne'
    (RawBox.no_axis_root H.stable H.failed (by omega) H.ne
      (H.degree.trans (Nat.le_succ _)) ht H.pair hw.ne') hz

theorem Weak.contact {a : ℝ[X]} {w : ℝ} (H : Weak K b) (ha : K.Contains a)
    (hw : 0 < w) (hz : Segment.pairing a b w = 0) : ∃ l, Contact K b a w l := by
  obtain ⟨l, ⟨hl, he, ho⟩, _⟩ := existsUnique_contact_height (H.stable a ha) hz
    (H.axes ha hw hz).1
  exact ⟨l, ha, hw, hl, he, ho⟩

/-- Finite tests with arbitrary actual sources, not restricted to corners. -/
structure Tests (K : RawBox n) (k : ℕ) where
  source : Fin k → ℝ[X]
  freq : Fin k → ℝ
  weight : Fin k → ℝ
  mem : ∀ i, K.Contains (source i)
  pos : ∀ i, 0 < freq i
  nonneg : ∀ i, 0 ≤ weight i
  used : ∃ i, 0 < weight i
  col : ∀ j : Fin (n + 1), (∑ i, weight i * moment (source i) (freq i) j) ≤ 0

theorem Weak.tests (H : Weak K b) : ∃ k ≤ n + 1, Nonempty (Tests K k) := by
  obtain ⟨k, hk, v, f, w, hf, hw, hu, hc⟩ := Witness.obstruction_of_failure H.stable H.failed
  exact ⟨k, hk, ⟨fun i ↦ K.corner (v i), f, w, fun i ↦ K.corner_contains _, hf, hw, hu, hc⟩⟩

namespace Tests

variable (T : Tests K k)

noncomputable section

/-- Weighted sum of physical evaluations. -/
def total (T : Tests K k) (f : ℝ[X]) : ℝ :=
  ∑ i, T.weight i * Segment.pairing (T.source i) f (T.freq i)

theorem expansion {f : ℝ[X]} (hd : f.natDegree ≤ n) :
    T.total f = ∑ j : Fin (n + 1), f.coeff j *
      ∑ i, T.weight i * moment (T.source i) (T.freq i) j := by
  simp only [total, pairing_eq_sum_moments _ _ hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem columns_zero (H : Full K b h) (j : Fin (n + 1)) :
    (∑ i, T.weight i * moment (T.source i) (T.freq i) j) = 0 := by
  have hn : 0 ≤ T.total b :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (T.nonneg i) (H.pair _ (T.mem i) _)
  rw [T.expansion H.degree] at hn
  refine (T.col j).eq_of_not_lt fun hj ↦ hn.not_gt ?_
  refine Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (H.positive (Nat.le_of_lt_succ i.isLt)).le (T.col i)) ?_
  exact ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg
    (H.positive (Nat.le_of_lt_succ j.isLt)) hj⟩

theorem zero (H : Full K b h) {f : ℝ[X]} (hd : f.natDegree ≤ n) : T.total f = 0 := by
  simp only [T.expansion hd, T.columns_zero H, mul_zero, Finset.sum_const_zero]

theorem high_pos (H : Full K b h) : 0 < T.total h := by
  obtain ⟨i, hi⟩ := T.used
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (T.nonneg j) (H.high.pair _ (T.mem j) _).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (H.high.pair _ (T.mem i) _)⟩

theorem contact (H : Full K b h) (i : Fin k) (hi : T.weight i ≠ 0) :
    ∃ l, Contact K b (T.source i) (T.freq i) l := by
  apply H.toWeak.contact (T.mem i) (T.pos i)
  have hz := T.zero H H.degree
  have hp (j : Fin k) := mul_nonneg (T.nonneg j) (H.pair _ (T.mem j) (T.freq j))
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ hp j)).mp hz i (Finset.mem_univ _))).resolve_left hi

end

end Tests

end SPR.General.Regular
