import SPR.General.Essential.Tangent
import SPR.General.Cover.Patch

/-!
# Two opposite contact vertices

Every positive-frequency contact misses one region of each parity.
On each parity both choices occur, since otherwise a solution for one
parity face would pay every contact in a positive dependence.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular Cover Set RadiusBound

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]}

namespace Node

/-- A source lies strictly away from the specified extreme pattern
in at least one coordinate. -/
def Away (R : Node K b) (g : Label) : Prop :=
  ∃ i : Fin (n + 1), i.val % 2 = g.1.val ∧
    if 0 < (-1 : ℝ) ^ (i.val / 2) * direction g then R.den.coeff i < K.upper i
    else K.lower i < R.den.coeff i

private theorem sign (R : Node K b) (H : Weak K b) {w : ℝ} (hw : 0 < w)
    (he : w ^ 2 / (1 + w ^ 2) = R.x) {g : Label} (h : R.Away g) :
    0 < direction g * (if g.1.val = 0 then (evenAxis b).eval (w^2)
      else w^2 * (oddAxis b).eval (w^2)) := by
  obtain ⟨i, hi, h⟩ := h
  have hz := R.physical H he
  have hh := H.axes R.mem hw hz
  let a := (-1 : ℝ) ^ (i.val / 2)
  let y := if i.val % 2 = 0 then (evenAxis b).eval (w^2) else w^2 * (oddAxis b).eval (w^2)
  have ha : a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hy : y ≠ 0 := by
    unfold y
    split
    · exact hh.1
    · exact mul_ne_zero (pow_ne_zero _ hw.ne') hh.2
  have hm := RawBox.extreme_at_contact H.pair R.mem hw.ne' hz i
  have hs : 0 < a * direction g * (a * y) := by
    split at h <;> rename_i ho
    · exact mul_pos ho ((lt_or_gt_of_ne (mul_ne_zero ha hy)).resolve_left
        fun h' ↦ h.ne (hm.2 h'))
    · exact mul_pos_of_neg_of_neg
        (lt_of_le_of_ne (le_of_not_gt ho) (mul_ne_zero ha (direction_ne g)))
        ((lt_or_gt_of_ne (mul_ne_zero ha hy)).resolve_right fun h' ↦ h.ne (hm.1 h').symm)
  rw [mul_mul_mul_comm] at hs
  rw [← hi]
  exact pos_of_mul_pos_right hs (mul_self_nonneg _)

/-- Opposite labels on one axis cannot both hold at an interior node. -/
theorem misses (R : Node K b) (H : Weak K b) (hr : R.x ∈ Ioo 0 1) (p : Fin 2) :
    ¬R.Away (p, false) ∨ ¬R.Away (p, true) := by
  obtain ⟨w, hw, he⟩ := Loss.positive_frequency hr
  apply or_iff_not_imp_left.mpr
  intro hf ht
  have h₀ := R.sign H hw he (not_not.mp hf)
  have h₁ := R.sign H hw he ht
  simp only [direction, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul] at h₀ h₁
  linarith

end Node

theorem each_label (H : Weak K b) (g : Label) :
    ∃ R : Node K b, R.x ∈ Ioo 0 1 ∧ ¬R.Away g := by
  by_contra! h
  have hn := H.order
  let j : Fin (n + 1) := ⟨g.1.val, by omega⟩
  let L := K.face j (direction g)
  have hs : L.Stable := fun a ha ↦ H.stable a (RawBox.face_sub ha)
  obtain ⟨v, hv⟩ := positive_rows hs (RawBox.face_solved H.stable (by omega) _ _)
  have ha := L.corner_contains 0
  have h0 := hv _ ha 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hv _ ha 1 ⟨zero_le_one, le_rfl⟩
  rw [rowDot_compactRow_zero] at h0
  rw [rowDot_compactRow_one ha.1.le] at h1
  have hp (R : Node K b) : 0 < rowDot R.row v := by
    rw [Node.row]
    rcases R.unit.1.eq_or_lt with h₀ | hl
    · rw [← h₀, rowDot_compactRow_zero]
      exact mul_pos (pos_of_mul_pos_left h0 (L.coeff_pos ha 0).le) (K.coeff_pos R.mem 0)
    rcases R.unit.2.eq_or_lt with h₁ | hu
    · rw [h₁, rowDot_compactRow_one R.mem.1.le]
      exact mul_pos (pos_of_mul_pos_left h1 (L.coeff_pos ha (Fin.last n)).le)
        (K.coeff_pos R.mem (Fin.last n))
    obtain ⟨i, hi, hi'⟩ := h R ⟨hl, hu⟩
    obtain ⟨w, hw, he⟩ := Loss.positive_frequency ⟨hl, hu⟩
    have ht := (coeff_eq_zero_of_natDegree_lt (H.degree.trans_lt (Nat.lt_succ_self _))).symm.le
    have hb := RawBox.no_axis_root H.stable H.failed (by omega) H.ne
      (H.degree.trans (Nat.le_succ _)) ht H.pair hw.ne'
    have hj : i.val % 2 = j.val % 2 := hi.trans (Nat.mod_eq_of_lt g.1.isLt).symm
    exact hv _ (RawBox.contact_face H.stable (by omega) H.pair R.mem hw.ne' hb
      (R.physical H he) (direction_ne g) hj hi') _ R.unit
  obtain ⟨D, _⟩ := exists_balance H
  exact (Finset.sum_pos (fun i _ ↦ mul_pos (D.pos i) (hp (D.node i)))
    ⟨D.start, Finset.mem_univ _⟩).ne' (D.total v)

/-- The two projections of a subset of a square are both onto. -/
private theorem diagonal {P : Bool → Bool → Prop} (he : ∀ s, ∃ t, P s t)
    (ho : ∀ t, ∃ s, P s t) : ∃ t, P false t ∧ P true (!t) := by
  obtain ⟨a, ha⟩ := he false
  obtain ⟨b, hb⟩ := he true
  by_cases h : b = !a
  · exact ⟨a, ha, h ▸ hb⟩
  have heq : b = a := by cases a <;> cases b <;> simp_all
  subst b
  obtain ⟨s, hs⟩ := ho (!a)
  cases s
  · exact ⟨!a, hs, by simpa using hb⟩
  · exact ⟨a, ha, hs⟩

/-- The odd label paired with each even label. -/
def partner (a s : Bool) : Bool := if s then !a else a

theorem opposite (H : Weak K b) :
    ∃ a, ∀ s, ∃ R : Node K b, R.x ∈ Ioo 0 1 ∧
      ¬R.Away (0, s) ∧ ¬R.Away (1, partner a s) := by
  let P (s t : Bool) := ∃ R : Node K b, R.x ∈ Ioo 0 1 ∧ ¬R.Away (0, s) ∧ ¬R.Away (1, t)
  have he (s) : ∃ t, P s t := by
    obtain ⟨R, hr, hs⟩ := each_label H (0, s)
    rcases R.misses H hr 1 with h | h
    · exact ⟨false, R, hr, hs, h⟩
    · exact ⟨true, R, hr, hs, h⟩
  have ho (t) : ∃ s, P s t := by
    obtain ⟨R, hr, ht⟩ := each_label H (1, t)
    rcases R.misses H hr 0 with h | h
    · exact ⟨false, R, hr, h, ht⟩
    · exact ⟨true, R, hr, h, ht⟩
  obtain ⟨a, h₀, h₁⟩ := diagonal he ho
  refine ⟨a, ?_⟩
  rintro (_ | _)
  · exact h₀
  · exact h₁

end

end SPR.General.Essential
