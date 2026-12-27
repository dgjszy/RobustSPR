import SPR.N8.CornerCapacity
import SPR.N8.PhaseChart

/-!
# The chart of a physical witness

The weak endpoints select the support, and the actual physical masses determine
the orientation in each endpoint case. The lifted phases at all positive rows
then satisfy the two-cut lemma, including when both weak ends vanish.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

namespace PhaseChart

variable {K : Box 8} {b : ℝ[X]} {k : PhaseChart} {T : FiniteContactWitness K b}

/-- A chart agrees with the actual coefficients and orientation. -/
structure Matches (k : PhaseChart) (T : FiniteContactWitness K b) : Prop where
  left : k.offset = if b.coeff 0 = 0 then 1 else 0
  right : k.dropTop = if b.coeff 8 = 0 then 1 else 0
  sign : if k.offset = 1 ∨ k = .negative then T.orientation < 0 else 0 < T.orientation

/-- The selected zero row is negative, the selected infinite row positive.
In the remaining case the sign at the first physical row decides the chart. -/
theorem exists_matching (T : FiniteContactWitness K b) : ∃ k : PhaseChart, k.Matches T := by
  by_cases hz : b.coeff 0 = 0
  · by_cases ho : b.coeff 8 = 0
    · exact ⟨.both, by constructor <;> simp [offset, dropTop, hz, ho, T.zero_orient hz]⟩
    · exact ⟨.origin, by constructor <;> simp [offset, dropTop, hz, ho, T.zero_orient hz]⟩
  by_cases ho : b.coeff 8 = 0
  · exact ⟨.infinity, by
      constructor <;> simp +decide [offset, dropTop, hz, ho, T.top_orient ⟨hz, ho⟩]⟩
  have h : T.orientation ≠ 0 := by
    have hh := (T.physical 0 (by simp [finiteContactIndices, hz, ho])).2.2.1
    intro h0
    simp [h0] at hh
  rcases lt_or_gt_of_ne h with hn | hp
  · exact ⟨.negative, by constructor <;> simp [offset, dropTop, hz, ho, hn]⟩
  · exact ⟨.positive, by constructor <;> simp +decide [offset, dropTop, hz, ho, hp]⟩

theorem Matches.loss (h : k.Matches T) : endLoss b = k.offset + k.dropTop := by
  rw [endLoss, h.left, h.right]

private theorem mem_rowIndex_image (k : PhaseChart) (j : Fin 9) :
    j ∈ Finset.univ.image k.rowIndex ↔ k.offset ≤ (j : ℕ) ∧ (j : ℕ) < k.offset + k.rows := by
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    change k.offset ≤ k.offset + (i : ℕ) ∧ k.offset + (i : ℕ) < k.offset + k.rows
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  · rintro ⟨hlo, hhi⟩
    let i : Fin k.rows := ⟨(j : ℕ) - k.offset, by omega⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext (by
      change k.offset + ((j : ℕ) - k.offset) = (j : ℕ)
      omega)⟩


/-- The consecutive reindexing covers precisely all the positive positions. -/
theorem Matches.indices (h : k.Matches T) :
    finiteContactIndices b = Finset.univ.image k.rowIndex := by
  have h₀ : b.coeff 0 = 0 ↔ k.offset = 1 := by rw [h.left]; split <;> simp_all
  have h₈ : b.coeff 8 = 0 ↔ k.dropTop = 1 := by rw [h.right]; split <;> simp_all
  ext i
  rw [mem_rowIndex_image]
  simp only [finiteContactIndices, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h₀, h₈]
  cases k <;> simp [offset, dropTop, rows] <;> omega

theorem Matches.mem (h : k.Matches T) (i : Fin k.rows) : k.rowIndex i ∈ finiteContactIndices b := by
  rw [h.indices]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The chart sign is the sign of the actual uncompactified height. -/
theorem Matches.up_iff (h : k.Matches T) (i : Fin k.rows) :
    k.up i = true ↔ 0 < T.height (k.rowIndex i) := by
  have hp := (T.physical _ (h.mem i)).2.2.1
  have hs := h.sign
  have he : 8 - (k.rowIndex i).val + (k.offset + i.val) = 8 := by
    have hle : k.offset + i.val < 9 := (k.rowIndex i).isLt
    change 8 - (k.offset + i.val) + (k.offset + i.val) = 8
    omega
  have ht := congrArg (fun n : ℕ ↦ (-1 : ℝ)^n) he
  dsimp only at ht
  rw [pow_add, pow_add, neg_one_pow_eq_pow_mod_two i.val] at ht
  have haux {x y z : ℝ} (hp : 0 < x * (y * z)) (hy : y = 1 ∨ y = -1) :
      0 < z ↔ (0 < x ∧ y = 1) ∨ (x < 0 ∧ y = -1) := by
    rcases hy with rfl | rfl <;> norm_num at hp ⊢
    · rcases mul_pos_iff.mp hp with h | h <;> constructor <;> intro <;> linarith
    · rcases mul_neg_iff.mp hp with h | h <;> constructor <;> intro <;> linarith
  rw [haux hp (by
    rw [neg_one_pow_eq_pow_mod_two]
    have hmod : (8 - (k.rowIndex i).val) % 2 = 0 ∨ (8 - (k.rowIndex i).val) % 2 = 1 :=
      by omega
    rcases hmod with hm | hm <;> simp [hm])]
  have hpar : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hpar with hpar | hpar <;> cases k <;>
    norm_num +decide [offset, up, hpar] at hs ht ⊢ <;> grind

variable (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))

include hs hf in
/-- The actual lifted contact phases of a matching witness obey all the constraints. -/
theorem Matches.admissible (h : k.Matches T) :
    k.Admissible (fun i ↦ phaseCell (B.angle (T.frequency (k.rowIndex i))))
      (fun i ↦ phaseCell (rootPhase (T.denominator (k.rowIndex i))
        (T.frequency (k.rowIndex i)))) := by
  let b := numeratorPoly D.weak
  have hr (i : Fin k.rows) := T.phase_cells hs hf D B (h.mem i)
  obtain ⟨_, hd, hl, _, _⟩ := weakReference_properties hs D
  change b.natDegree = 7 ∨ b.natDegree = 8 at hd
  have hb : b.natDegree + k.dropTop = 8 := by
    rw [h.right]
    change b.natDegree + (if b.coeff 8 = 0 then 1 else 0) = 8
    rcases hd with hd | hd
    · have ht : b.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [if_pos ht, hd]
    · have ht : b.coeff 8 ≠ 0 := by rw [← hd, coeff_natDegree]; exact hl.ne'
      rw [if_neg ht, hd]
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with h₀ | h₀
    · subst j; exact le_rfl
    have hsq := T.ordered _ (h.mem i) _ (h.mem j) (k.rowIndex_strictMono h₀)
    have hiw := (T.physical _ (h.mem i)).1
    have hjw := (T.physical _ (h.mem j)).1
    have hw : T.frequency (k.rowIndex i) < T.frequency (k.rowIndex j) := by nlinarith
    have hdeg : 0 < B.core.natDegree := by
      have H := B.core_degree
      change B.core.natDegree + (if B.origin then 1 else 0) = b.natDegree at H
      split at H <;> omega
    exact (hr i).1.index_mono (hr j).1 (B.angle_strictMono hdeg hw).le
  · intro i
    have hlo := (hr i).2.2.1
    have hhi := (hr i).2.2.2.1
    simp only [B.hasOrigin] at hlo
    refine ⟨h.left.trans_le hlo, ?_⟩
    exact (Nat.add_lt_add_right hhi k.dropTop).trans_eq hb
  · exact fun i ↦ (hr i).2.2.2.2.1
  · intro i
    simp only [h.up_iff]
    exact (hr i).2.2.2.2.2
  · intro i j hij
    exact T.sourceCells_drop_le_one hs hf D B (h.mem i) (h.mem j) (k.rowIndex_strictMono hij)

end PhaseChart
end
end SPR.N8
