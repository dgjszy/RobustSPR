import SPR.General.WideBoxes.Definitions
import SPR.General.CompactRows

/-!
# Four subsets determined by relative distance from a parity face

The distance parameter measures the missing part of one active
interval. Indices of the same parity with the same oriented change
share one subset. The parameterization works with frozen coefficients.
-/

namespace SPR.General.Cover

open WideBoxes Set

variable {n : ℕ} {K J : RawBox n} {S : Finset (Fin (n + 1))} {δ : ℝ}

noncomputable section

/-- Parity and sign. There are four possible labels at every order. -/
abbrev Label := Fin 2 × Bool

/-- The signed readout for a parity. -/
def direction (g : Label) : ℝ := if g.2 then 1 else -1

theorem direction_ne (g : Label) : direction g ≠ 0 := by
  unfold direction
  split <;> norm_num

/-- Relative coefficient positions in the unit cube. -/
def mix (K : RawBox n) (z : RowSpace n) : RowSpace n :=
  fun i ↦ K.lower i + z i * (K.upper i - K.lower i)

theorem mix_mem (K : RawBox n) {z : RowSpace n} (hz : z ∈ Icc 0 1) (i) :
    K.lower i ≤ mix K z i ∧ mix K z i ≤ K.upper i := by
  have h₀ : 0 ≤ z i := hz.1 i
  have h₁ : z i ≤ 1 := hz.2 i
  have hw := sub_nonneg.mpr (K.ordered i)
  exact ⟨le_add_of_nonneg_right (mul_nonneg h₀ hw),
    by unfold mix; linarith [mul_le_mul_of_nonneg_right h₁ hw]⟩

private theorem coordinate {l u q : ℝ} (h : l ≤ q ∧ q ≤ u) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ l + z * (u - l) = q := by
  rcases (h.1.trans h.2).eq_or_lt with e | e
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have hp := sub_pos.mpr e
  refine ⟨(q-l)/(u-l), div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  ring

theorem mix_surj {q : RowSpace n} (hq : q ∈ Icc K.lower K.upper) :
    ∃ z ∈ Icc (0 : RowSpace n) 1, mix K z = q := by
  choose z hz using fun i ↦ coordinate ⟨hq.1 i, hq.2 i⟩
  exact ⟨z, ⟨fun i ↦ (hz i).1, fun i ↦ (hz i).2.1⟩, funext fun i ↦ (hz i).2.2⟩

/-- Missing the far endpoint by at least δ times the original width,
in at least one of the indicated coordinates. -/
def region (S : Finset (Fin (n + 1))) (δ : ℝ) (g : Label) : Set (RowSpace n) :=
  Icc 0 1 ∩ ⋃ i ∈ S, {z | i.val % 2 = g.1.val ∧
    if 0 < (-1 : ℝ)^(i.val / 2) * direction g then z i ≤ 1 - δ else δ ≤ z i}

theorem compact_region (S : Finset (Fin (n + 1))) (δ : ℝ) (g : Label) :
    IsCompact (region S δ g) := by
  apply isCompact_Icc.inter_right
  apply S.finite_toSet.isClosed_biUnion
  intro i _
  simp only [setOf_and]
  apply IsClosed.inter isClosed_const
  split <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem mem_region {z : RowSpace n} {g : Label} (hz : z ∈ region S δ g) :
    ∃ i ∈ S, i.val % 2 = g.1.val ∧
      if 0 < (-1 : ℝ)^(i.val / 2) * direction g then z i ≤ 1 - δ else δ ≤ z i := by
  simpa only [mem_iUnion, mem_setOf_eq, exists_prop] using hz.2

/-- A subbox can lose width at both ends. It loses at least half the
total decrease at one endpoint. -/
def Narrow (K J : RawBox n) (θ : ℝ) : Prop :=
  (∀ i, K.lower i ≤ J.lower i ∧ J.upper i ≤ K.upper i) ∧
    ∃ i, K.lower i < K.upper i ∧ J.upper i - J.lower i ≤ θ * (K.upper i - K.lower i)

private theorem choose_sign (i : Fin (n + 1)) (h : Prop) :
    ∃ g : Label, i.val % 2 = g.1.val ∧
      (0 < (-1 : ℝ)^(i.val / 2) * direction g ↔ h) := by
  let p : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have hn : (-1 : ℝ)^(i.val / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases lt_or_gt_of_ne hn with hn | hn
  · by_cases a : h
    · exact ⟨(p, false), rfl, by simp [direction, a, hn]⟩
    · exact ⟨(p, true), rfl, by simp [direction, a, hn.not_gt]⟩
  · by_cases a : h
    · exact ⟨(p, true), rfl, by simp [direction, a, hn]⟩
    · exact ⟨(p, false), rfl, by simp [direction, a, hn.not_gt]⟩

/-- One label works for every member of J, before choosing any frequency. -/
theorem Narrow.one_label {θ : ℝ} (h : Narrow K J θ)
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) :
    ∃ g, ∀ q ∈ Icc J.lower J.upper, ∃ z ∈ region S ((1 - θ) / 2) g, mix K z = q := by
  obtain ⟨i, hw, hsmall⟩ := h.2
  let δ := (1 - θ) / 2
  let w := K.upper i - K.lower i
  let hright := J.upper i ≤ K.upper i - δ * w
  obtain ⟨g, hp, hg⟩ := choose_sign i hright
  refine ⟨g, fun q hq ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := mix_surj (K := K) (q := q)
    ⟨fun j ↦ (h.1 j).1.trans (hq.1 j), fun j ↦ (hq.2 j).trans (h.1 j).2⟩
  refine ⟨z, ⟨hz, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨(ht i).mp hw, hp, ?_⟩⟩⟩, he⟩
  have hi : K.lower i + z i * w = q i := congrFun he i
  have hw' : 0 < w := sub_pos.mpr hw
  have heq : θ * w + 2 * (δ * w) = w := by unfold δ; ring
  have hwid : w = K.upper i - K.lower i := rfl
  change J.upper i - J.lower i ≤ θ * w at hsmall
  split
  · rename_i hh
    have hu : J.upper i ≤ K.upper i - δ * w := hg.mp hh
    apply le_of_mul_le_mul_right _ hw'
    change z i * w ≤ (1 - δ) * w
    linarith [hq.2 i]
  · rename_i hh
    have hl : K.upper i - δ * w < J.upper i := lt_of_not_ge (mt hg.mpr hh)
    apply le_of_mul_le_mul_right _ hw'
    change δ * w ≤ z i * w
    linarith [hq.1 i]

end

end SPR.General.Cover
