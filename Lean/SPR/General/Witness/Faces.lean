import SPR.General.Witness.Opening

/-!
# A contact on a proper subbox fixes a whole parity

Each positive frequency uses the same alternating endpoint pattern on
a given axis once the sign of that numerator component is known.
Losing even one endpoint of a coefficient interval fixes this sign
at every contact of the smaller box, including when the old coefficient
was frozen.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial RadiusBound Set

variable {n : ℕ} {J K : RawBox n}

noncomputable section

/-- Proper inclusion only requires one endpoint to have moved. -/
def Proper (K J : RawBox n) : Prop :=
  (∀ i, J.lower i ≤ K.lower i ∧ K.upper i ≤ J.upper i) ∧
  ∃ j, J.lower j < K.lower j ∨ K.upper j < J.upper j

theorem Proper.mem (h : K.Proper J) {a : ℝ[X]} (ha : K.Contains a) : J.Contains a :=
  ⟨ha.1, fun i ↦ ⟨(h.1 i).1.trans (ha.2 i).1, (ha.2 i).2.trans (h.1 i).2⟩⟩

/-- The parity component multiplying a coefficient of the denominator,
with the positive odd-axis frequency factor included. -/
private def readout (b : ℝ[X]) (w : ℝ) (j : ℕ) :=
  if j % 2 = 0 then (evenAxis b).eval (w^2) else w^2 * (oddAxis b).eval (w^2)

private def orient (j : ℕ) := (-1 : ℝ) ^ (j/2)

private theorem sign_change {a b : ℝ[X]} (ha : J.Contains a) {w : ℝ}
    (hz : Segment.pairing a b w = 0) (j : Fin (n + 1)) (r : ℝ)
    (hr : J.lower j ≤ r ∧ r ≤ J.upper j) :
    ∃ p, J.Contains p ∧ p.coeff j = r ∧
      Segment.pairing p b w =
        (r - a.coeff j) * (orient j * readout b w j) * (w^2)^((j : ℕ)/2) := by
  let x : RowSpace n := fun i ↦ a.coeff i
  refine ⟨polynomial (Function.update x j r), J.contains_polynomial _ ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self]
      exact hr
    · rw [Function.update_of_ne hi]
      exact ha.2 i
  · rw [polynomial_coeff, Function.update_self]
  · have he := shifted_pairing ha b j (r - a.coeff j) w
    simp only [show a.coeff j + (r - a.coeff j) = r by ring, hz, zero_add] at he
    dsimp only [x]
    rw [he]
    unfold orient readout
    rw [neg_eq_neg_one_mul (w^2), mul_pow]
    ring

/-- At a contact a genuinely moving coordinate is used with a nonzero
multiplier. Moving it to an interior value would otherwise preserve equality. -/
private theorem active {a b : ℝ[X]} (hs : J.Stable) (hn : 2 ≤ n)
    (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (ha : J.Contains a) {w : ℝ} (hne : w ≠ 0) (hb : Segment.value b (axis w) ≠ 0)
    (hz : Segment.pairing a b w = 0) {j : Fin (n + 1)} (hj : J.lower j < J.upper j) :
    orient j * readout b w j ≠ 0 := by
  intro he
  obtain ⟨r, hl, hu⟩ := exists_between hj
  obtain ⟨p, hp, hj', hv⟩ := sign_change ha hz j r ⟨hl.le, hu.le⟩
  rw [he, mul_zero, zero_mul] at hv
  exact hb (zero_of_room hs hn hw hp j (hj' ▸ hl) (hj' ▸ hu) hne hv)

private theorem minimizes {a b : ℝ[X]}
    (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (ha : J.Contains a) {w : ℝ} (hne : w ≠ 0) (hz : Segment.pairing a b w = 0)
    (j : Fin (n + 1)) :
    (0 < orient j * readout b w j → a.coeff j = J.lower j) ∧
    (orient j * readout b w j < 0 → a.coeff j = J.upper j) := by
  have sign (r) (hr : J.lower j ≤ r ∧ r ≤ J.upper j) :
      0 ≤ (r - a.coeff j) * (orient j * readout b w j) := by
    obtain ⟨p, hp, _, he⟩ := sign_change ha hz j r hr
    exact nonneg_of_mul_nonneg_left ((hw p hp w).trans_eq he)
      (pow_pos (sq_pos_of_ne_zero hne) _)
  have hl := sign _ ⟨le_rfl, J.ordered j⟩
  have hu := sign _ ⟨J.ordered j, le_rfl⟩
  constructor
  · intro h
    exact le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_left hl h)) (ha.2 j).1
  · intro h
    exact le_antisymm (ha.2 j).2 (sub_nonpos.mp (nonpos_of_mul_nonneg_left hu h))

/-- On a failed stable box a positive-frequency contact of a nonzero weak
numerator uses both parity components. The leading interval is included. -/
theorem active_axes {a b : ℝ[X]} (hs : J.Stable) (hn : 2 ≤ n) (hf : ¬ J.Solved)
    (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (ha : J.Contains a) {w : ℝ} (hne : w ≠ 0) (hb : Segment.value b (axis w) ≠ 0)
    (hz : Segment.pairing a b w = 0) :
    (evenAxis b).eval (w ^ 2) ≠ 0 ∧ (oddAxis b).eval (w ^ 2) ≠ 0 := by
  obtain ⟨⟨i, hi, hei⟩, ⟨j, hj, hoj⟩⟩ := both_parities (by omega) hs hf
  constructor
  · have he := right_ne_zero_of_mul (active hs hn hw ha hne hb hz hei)
    simpa [readout, hi] using he
  · have ho := right_ne_zero_of_mul (active hs hn hw ha hne hb hz hoj)
    simp only [readout, hj, one_ne_zero, if_false] at ho
    exact right_ne_zero_of_mul ho

/-- On each parity the common sign of the multiplier determines the
corresponding extreme coefficient, including any frozen coordinates. -/
theorem extreme_at_contact {a b : ℝ[X]}
    (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (ha : J.Contains a) {w : ℝ} (hne : w ≠ 0) (hz : Segment.pairing a b w = 0)
    (j : Fin (n + 1)) :
    let y := if j.val % 2 = 0 then (evenAxis b).eval (w^2) else w^2 * (oddAxis b).eval (w^2)
    (0 < (-1 : ℝ) ^ (j.val / 2) * y → a.coeff j = J.lower j) ∧
      ((-1 : ℝ) ^ (j.val / 2) * y < 0 → a.coeff j = J.upper j) :=
  minimizes hw ha hne hz j

/-- The selected face freezes one parity at consistent endpoints. -/
def face (J : RawBox n) (j : Fin (n + 1)) (d : ℝ) : RawBox n :=
  let fixed (i : Fin (n + 1)) := (i : ℕ) % 2 = (j : ℕ) % 2
  { lower := fun i ↦ if fixed i ∧ ¬ 0 < orient i * d then J.upper i else J.lower i
    upper := fun i ↦ if fixed i ∧ 0 < orient i * d then J.lower i else J.upper i
    positive := by
      intro i
      split
      · exact (J.positive i).trans_le (J.ordered i)
      · exact J.positive i
    ordered := by
      intro i
      split_ifs with a b c
      · exact (a.2 b.2).elim
      · exact le_rfl
      · exact le_rfl
      · exact J.ordered i }

theorem face_sub {a : ℝ[X]} {j : Fin (n + 1)} {d : ℝ}
    (ha : (J.face j d).Contains a) : J.Contains a := by
  refine ⟨ha.1, fun i ↦ ?_⟩
  have h := ha.2 i
  simp only [face] at h
  split_ifs at h <;> constructor <;> linarith [J.ordered i]

theorem face_solved (hs : J.Stable) (hn : 1 ≤ n) (j : Fin (n + 1)) (d : ℝ) :
    (J.face j d).Solved := by
  by_contra hf
  have hh : (J.face j d).Stable := fun a ha ↦ hs a (face_sub ha)
  obtain ⟨⟨x, hx, hw⟩, ⟨y, hy, hv⟩⟩ := both_parities hn hh hf
  have fix (i : Fin (n + 1)) (hi : (i : ℕ) % 2 = (j : ℕ) % 2) :
      (J.face j d).upper i = (J.face j d).lower i := by
    simp only [face, hi, true_and]
    by_cases h : 0 < orient i * d <;> simp [h]
  rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
  · exact hw.ne (fix x (hx.trans h.symm)).symm
  · exact hv.ne (fix y (hy.trans h.symm)).symm

private theorem endpoint_pattern {a b : ℝ[X]} (ha : J.Contains a) {w : ℝ} (hne : w ≠ 0)
    (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (hz : Segment.pairing a b w = 0) {j : Fin (n + 1)} {d : ℝ}
    (h : 0 < d * readout b w j) : (J.face j d).Contains a := by
  refine ⟨ha.1, fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) % 2 = (j : ℕ) % 2
  · have he : readout b w i = readout b w j := by simp only [readout, hi]
    have hd : d ≠ 0 := left_ne_zero_of_mul h.ne'
    have ho : orient i ≠ 0 := pow_ne_zero _ (by norm_num)
    have eq : orient i * d * (d * readout b w j) =
        orient i * readout b w i * d^2 := by rw [he]; ring
    have hs := minimizes hw ha hne hz i
    rcases lt_or_gt_of_ne (mul_ne_zero ho hd) with hneg | hpos
    · have hm := hs.2 (neg_of_mul_neg_left (eq ▸ mul_neg_of_neg_of_pos hneg h) (sq_nonneg d))
      simp [face, hi, hneg.not_gt, hneg.le, hm]
    · have hm := hs.1 (pos_of_mul_pos_left (eq ▸ mul_pos hpos h) (sq_nonneg d))
      simp [face, hi, hpos, hpos.not_ge, hm]
  · simpa [face, hi] using ha.2 i

/-- Leaving the alternating face opposite to d in even one active
coordinate forces the entire parity of a contact onto the d face. -/
theorem contact_face {a b : ℝ[X]} (hs : J.Stable) (hn : 2 ≤ n)
    (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (ha : J.Contains a) {w : ℝ} (hne : w ≠ 0) (hb : Segment.value b (axis w) ≠ 0)
    (hz : Segment.pairing a b w = 0) {i j : Fin (n + 1)} {d : ℝ} (hd : d ≠ 0)
    (hij : (i : ℕ) % 2 = (j : ℕ) % 2)
    (hi : if 0 < (-1 : ℝ) ^ ((i : ℕ) / 2) * d then a.coeff i < J.upper i
          else J.lower i < a.coeff i) :
    (J.face j d).Contains a := by
  change (if 0 < orient i * d then a.coeff i < J.upper i else J.lower i < a.coeff i) at hi
  have hact : J.lower i < J.upper i := by
    split at hi
    · exact (ha.2 i).1.trans_lt hi
    · exact hi.trans_le (ha.2 i).2
  have hnz := active hs hn hw ha hne hb hz hact
  have he := minimizes hw ha hne hz i
  have ho : orient i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp : 0 < (orient i * d) * (orient i * readout b w i) := by
    split at hi
    · rename_i h
      exact mul_pos h ((lt_or_gt_of_ne hnz).resolve_left fun h' ↦ hi.ne (he.2 h'))
    · rename_i h
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt h) (mul_ne_zero ho hd))
        ((lt_or_gt_of_ne hnz).resolve_right fun h' ↦ hi.ne (he.1 h').symm)
  have hr : readout b w i = readout b w j := by simp only [readout, hij]
  rw [hr, mul_mul_mul_comm] at hp
  exact endpoint_pattern ha hne hw hz (pos_of_mul_pos_right hp (mul_self_nonneg _))

/-- All nonzero-frequency contacts on a proper subbox use one common
endpoint pattern on an entire parity. The same full-degree polynomial
strictly separates every such contact. -/
theorem Proper.contact_solution (h : K.Proper J) (hs : J.Stable) (hn : 2 ≤ n)
    {b : ℝ[X]} (hw : ∀ p, J.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (hb : ∀ w, w ≠ 0 → Segment.value b (axis w) ≠ 0) :
    ∃ c : ℝ[X], c.natDegree = n ∧
      (∀ i : Fin (n + 1), 0 ≤ c.coeff i) ∧ (0 < c.coeff 0 ∧ 0 < c.coeff n) ∧
      ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → Segment.pairing a b w = 0 →
        0 < Segment.pairing a c w := by
  obtain ⟨j, hj⟩ := h.2
  let d := if J.lower j < K.lower j then -orient j else orient j
  have hstable : (J.face j d).Stable := fun a ha ↦ hs a (face_sub ha)
  obtain ⟨c, hc, hh⟩ := face_solved hs (by omega) j d
  have hp := (J.face j d).corner_contains 0
  have h₀ := zero_pos hp (hh _ hp 0)
  have hne : c ≠ 0 := by intro he; simp [he] at h₀
  obtain ⟨p, hmem, _⟩ := (J.face j d).projective_of_contains hp
  have hnn := Pole.coeff_nonneg hmem.1 hmem.2.1
    ((J.face j d).stable_iff_projective.mp hstable _ hmem) hc hne
    (((J.face j d).ratio_iff_projective c).mp hh _ hmem)
  have ht : 0 < c.coeff n := (hnn n).lt_of_ne (by
    rw [← hc, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hne).symm)
  refine ⟨c, hc, fun i ↦ hnn i, ⟨h₀, ht⟩, fun a ha w hne hz ↦ ?_⟩
  have hm := h.mem ha
  have hwid : J.lower j < J.upper j := by
    rcases hj with hl | hu <;> linarith [h.1 j, K.ordered j]
  have hnz := active hs hn hw hm hne (hb w hne) hz hwid
  have he := minimizes hw hm hne hz j
  have hd : 0 < d * readout b w j := by
    unfold d
    split
    · rename_i hl
      rw [neg_mul, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt fun hp ↦
        (hl.trans_le (ha.2 j).1).ne (he.1 hp).symm) hnz
    · rename_i hl
      have hu := hj.resolve_left hl
      exact lt_of_le_of_ne (le_of_not_gt fun hp ↦
        ((ha.2 j).2.trans_lt hu).ne (he.2 hp)) hnz.symm
  exact (Segment.frequencySPR_iff_pairing_pos (hs a hm)).mp
    (hh a (endpoint_pattern hm hne hw hz hd)) w

end

end SPR.General.WideBoxes.RawBox
