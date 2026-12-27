import SPR.General.Loss.Frequency

/-!
# The reference index of a physical row

The full source phase differs by precisely one quadrant. In particular
a negative height forbids cell zero, and a positive height forbids the
last cell. Two positive contacts in the same reference cell use the
same corner and cannot go from a positive to a negative height.
-/

namespace SPR.General.Loss

open Polynomial RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

local notation "quarter" => (Real.pi / 2)

namespace Row

variable (R : Row K b) (B : ReferencePhase b)

/-- The index is used only in the interior. -/
def cell : ℕ := phaseCell (B.angle R.frequency)

/-- The physical source cell at an interior contact. -/
def sourceCell : ℕ := if 0 < R.scale then R.cell B + 1 else R.cell B - 1

theorem in_cell (h : Reference K b) (hi : R.Inside) :
    InPhaseCell (R.cell B) (B.angle R.frequency) := by
  have hw := (R.physical_data hi).1
  have ha := (B.angle_bounds h.min_degree hw).1
  obtain ⟨hE,hO⟩ := R.axes hi h
  obtain ⟨he,ho⟩ := axis_values_of_phase hw (B.value R.frequency)
  rw [he] at hE
  rw [ho] at hO
  exact phaseCell_spec ((mul_nonneg (Nat.cast_nonneg _) Real.pi_div_two_pos.le).trans ha.le)
    (right_ne_zero_of_mul hE) (right_ne_zero_of_mul hO)

theorem cell_range (h : Reference K b) (hi : R.Inside) :
    (if B.origin then 1 else 0) ≤ R.cell B ∧ R.cell B < b.natDegree := by
  obtain ⟨hl,hu⟩ := B.angle_bounds h.min_degree (R.physical_data hi).1
  exact ⟨(R.in_cell B h hi).index_le hl.le,(R.in_cell B h hi).index_lt hu.le⟩

theorem gap (h : Reference K b) (hi : R.Inside) :
    rootPhase R.den R.frequency - B.angle R.frequency =
      if 0 < R.scale then quarter else -quarter := by
  simp only [← R.height_pos hi]
  exact B.contact_gap R.mem.1 (h.stable _ R.mem) (h.weak _ R.mem)
    (R.physical_data hi).1 (R.value hi)

theorem first_bound (h : Reference K b) (hi : R.Inside) (hs : R.scale < 0) :
    1 ≤ R.cell B := by
  have hd := h.order
  have hp := phase_pos (h.stable _ R.mem) (by rw [R.mem.2.1]; omega) (R.physical_data hi).1
  have he := R.gap B h hi
  rw [if_neg hs.not_gt] at he
  apply (R.in_cell B h hi).index_le
  rw [Nat.cast_one,one_mul]
  linarith only [he,hp]

theorem in_source (h : Reference K b) (hi : R.Inside) :
    InPhaseCell (R.sourceCell B) (rootPhase R.den R.frequency) := by
  have he := R.gap B h hi
  have hr := R.in_cell B h hi
  unfold sourceCell
  by_cases hs : 0 < R.scale
  · rw [if_pos hs] at he ⊢
    rw [sub_eq_iff_eq_add.mp he,add_comm (Real.pi / 2)]
    exact hr.add_quarter
  · rw [if_neg hs] at he ⊢
    have hl := R.first_bound B h hi (lt_of_le_of_ne (le_of_not_gt hs) R.nz)
    unfold InPhaseCell at hr ⊢
    rw [Nat.cast_sub hl,Nat.cast_one]
    constructor <;> linarith only [hr.1,hr.2,he]

theorem source_range (h : Reference K b) (hi : R.Inside) : R.sourceCell B < n := by
  have hn := h.order
  have hd : 0 < R.den.natDegree := by rw [R.mem.2.1]; omega
  have hm := (R.in_source B h hi).index_lt (phase_lt_limit (h.stable _ R.mem) hd R.frequency).le
  exact hm.trans_eq R.mem.2.1

theorem selected (h : Reference K b) (hi : R.Inside) :
    R.den = corner K (quadrantEvenNegative (R.cell B)) (quadrantOddNegative (R.cell B)) := by
  have hr := R.physical_data hi
  obtain ⟨he,ho⟩ := R.axes hi h
  obtain ⟨hE,hO⟩ := axis_values_of_phase hr.1 (B.value R.frequency)
  have hp := B.amplitude_pos hr.1
  have off {u v : ℝ} (hu : 0 < u) : decide (u * v < 0) = decide (v < 0) := by
    have heq : u * v < 0 ↔ v < 0 :=
      ⟨fun hm ↦ neg_of_mul_neg_right hm hu.le,mul_neg_of_pos_of_neg hu⟩
    simp only [heq]
  obtain ⟨h₁,h₂⟩ := (R.in_cell B h hi).trig_signs
  rw [hr.2.2.1,contact_corner K b hr.1 he ho,hE,hO,off hp,off (div_pos hp hr.1),h₁,h₂]

theorem cell_mono {S : Row K b} (h : Reference K b) (hi : R.Inside) (hj : S.Inside)
    (hl : R.coord < S.coord) : R.cell B ≤ S.cell B :=
  (R.in_cell B h hi).index_mono (S.in_cell B h hj)
    (B.angle_strictMono h.min_degree (R.earlier hi hj hl)).le

/-- A downward switch in height strictly advances the weak cell. -/
theorem switch {S : Row K b} (h : Reference K b) (hi : R.Inside) (hj : S.Inside)
    (hl : R.coord < S.coord) (hp : 0 < R.scale) (hm : S.scale < 0) : R.cell B < S.cell B := by
  refine lt_of_le_of_ne (R.cell_mono B h hi hj hl) ?_
  intro heq
  have hd : R.den = S.den := by rw [R.selected B h hi,heq,← S.selected B h hj]
  have hd' : 0 < S.den.natDegree := by have := h.order; rw [S.mem.2.1]; omega
  have hR := R.in_source B h hi
  rw [hd] at hR
  have hc := hR.index_mono (S.in_source B h hj)
    (rootPhase_strictMono (h.stable _ S.mem) hd' (R.earlier hi hj hl)).le
  rw [sourceCell,sourceCell,if_pos hp,if_neg hm.not_gt,heq] at hc
  omega

end Row
end
end SPR.General.Loss

