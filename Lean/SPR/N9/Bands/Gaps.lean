import SPR.N9.Bands.Triple
import SPR.N9.Bands.Outside

/-!
# The four gaps on each axis

For T the gap follows the corresponding even band, for U it precedes
the odd band. The two bounding roots belong to the selected corner
of the marked row. At an extreme gap one bound is zero or a finite
point chosen for both T comparisons.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss

noncomputable section

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Bands

/-- Right endpoint after an even band. -/
def right (hs : K.Stable) (k : Fin 4) (y : ℝ) : ℝ :=
  if hk : k.val < 3 then lo hs false ⟨k.val + 1,by omega⟩ else y

/-- Left endpoint before an odd band. -/
def left (hs : K.Stable) (k : Fin 4) : ℝ :=
  if hk : 0 < k.val then hi hs true ⟨k.val - 1,by omega⟩ else 0

theorem flip (i j : Fin 4) (h : j.val = i.val + 1) : early j = !early i := by
  unfold early
  rcases Nat.mod_two_eq_zero_or_one i.val with hu | hu
  · have hh : j.val % 2 = 1 := by omega
    simp [hh,hu]
  · have hh : j.val % 2 = 0 := by omega
    simp [hh,hu]

theorem even_gap_side (k : Fin 4) : fixed true k = (!early k) := by
  cases he : early k <;> simp [fixed,he]

theorem odd_gap_side (k : Fin 4) : fixed false k = early k := by simp [fixed]

/-- Data at one common large finite position. -/
structure Fence (R : Realization K b d) where
  y : ℝ
  slots : ∀ i, R.t i < y
  roots : ∀ o u j, root R.ref.stable o u j < y
  sign : d.chart.top = false → ∀ v, 0 < (side K b false v).eval y

theorem fence (R : Realization K b d) : Nonempty (Fence R) := by
  obtain ⟨y,ht,hr,hs⟩ := R.outer
  exact ⟨⟨y,ht,hr,hs⟩⟩

variable (hs : K.Stable) {i j : Fin 4}

theorem right_before (y : ℝ) (h : i < j) : right hs i y ≤ lo hs false j := by
  have hm : i.val < 3 := by omega
  let k : Fin 4 := ⟨i.val + 1,by omega⟩
  rw [right,dif_pos hm]
  rcases eq_or_lt_of_le (show k ≤ j from Nat.succ_le_iff.mpr h) with he | hl
  · change lo hs false k ≤ _
    exact le_of_eq (congrArg (lo hs false) he)
  · exact (separate hs false _ _ hl).le

theorem left_after (h : i < j) : hi hs true i ≤ left hs j := by
  have hm : 0 < j.val := by omega
  let k : Fin 4 := ⟨j.val - 1,by omega⟩
  rw [left,dif_pos hm]
  rcases eq_or_lt_of_le (show i ≤ k by apply Fin.le_def.mpr; dsimp [k]; omega) with he | hl
  · exact le_of_eq (congrArg (hi hs true) he)
  · exact (separate hs true _ _ hl).le

theorem left_nonneg (k : Fin 4) : 0 ≤ left hs k := by
  unfold left
  split
  · exact (root_pos _ _ _ _).le
  · exact le_rfl

theorem left_lt (k : Fin 4) : left hs k < lo hs true k := by
  unfold left
  split
  · apply hi_lt_lo
    exact Fin.mk_lt_mk.mpr (by omega)
  · exact lo_pos _ _ _

theorem right_gt {R : Realization K b d} (F : Fence R) (k : Fin 4) :
    hi R.ref.stable false k < right R.ref.stable k F.y := by
  unfold right
  split
  · apply hi_lt_lo
    exact Fin.lt_def.mpr (Nat.lt_succ_self _)
  · exact F.roots _ _ _

end Bands

open Bands

namespace Hit

variable {i : Fin 10} {k : Fin 4} {front : Bool}

theorem even_gap (h : Hit d true k front i) (R : Realization K b d) (F : Fence R) :
    hi R.ref.stable false k < R.t i ∧ R.t i < right R.ref.stable k F.y := by
  have hc : choice false (d.cell i) = (!early k) := h.choices.2.trans (even_gap_side k)
  have ht := h.source
  constructor
  · have hl : level false k ≤ d.source i := by rw [ht]; cases front <;> simp [target,level]
    have he := R.after h.live false k hl
    rwa [hc] at he
  unfold right
  split
  · next hk =>
      let j : Fin 4 := ⟨k.val + 1,by omega⟩
      have hl : d.source i < level false j := by
        rw [ht]
        cases front <;> simp [target,level,j]
        omega
      have he := R.before h.live false j hl
      rwa [hc,← flip k j rfl] at he
  · exact F.slots i

theorem odd_gap (h : Hit d false k front i) (R : Realization K b d) :
    left R.ref.stable k < R.t i ∧ R.t i < lo R.ref.stable true k := by
  have hc : choice true (d.cell i) = early k := h.choices.2.trans (odd_gap_side k)
  have ht := h.source
  constructor
  · unfold left
    split
    · next hk =>
        let j : Fin 4 := ⟨k.val - 1,by omega⟩
        have hl : level true j ≤ d.source i := by
          rw [ht]
          cases front <;> simp [target,level,j] <;> omega
        have he := R.after h.live true j hl
        rwa [hc,flip j k (by dsimp [j]; omega)] at he
    · exact R.pos h.live
  have hl : d.source i < level true k := by rw [ht]; cases front <;> simp [target,level]
  have he := R.before h.live true k hl
  rwa [hc] at he

end Hit
end
end SPR.N9

