import SPR.General.Marginals.Spread

/-!
# Recovering hidden ratios when at least one lower power is fixed

A frozen lower power attains the least upper-to-lower marginal ratio.
Consequently the normalized marginals alone determine the exact family
among inputs with a frozen lower power, even if its index is not known.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K J : RawBox n}

/-- Some coefficient below degree n has zero width. -/
def FrozenBelow (K : RawBox n) : Prop :=
  ∃ i : Fin n, K.upper i.castSucc = K.lower i.castSucc

theorem spread_bound (K : RawBox n) (i : Fin n) :
    K.spread * K.envelope.lower i ≤ K.envelope.upper i := by
  rw [spread_times_lower]
  exact div_le_div_of_nonneg_right (K.ordered _) (K.positive _).le

theorem frozen_iff (K : RawBox n) (i : Fin n) :
    K.upper i.castSucc = K.lower i.castSucc ↔ K.envelope.upper i =
      K.spread * K.envelope.lower i := by
  rw [spread_times_lower]
  exact (div_left_inj' (K.positive _).ne').symm

theorem FrozenBelow.maximal (hk : K.FrozenBelow) (he : K.envelope = J.envelope) :
    J.spread ≤ K.spread := by
  obtain ⟨i, hi⟩ := hk
  have h := (K.frozen_iff i).mp hi
  rw [he] at h
  exact le_of_mul_le_mul_right ((J.spread_bound i).trans_eq h) (J.lower_pos i)

theorem FrozenBelow.equality (hk : K.FrozenBelow) (hj : J.FrozenBelow)
    (he : K.envelope = J.envelope) : K.spread = J.spread :=
  le_antisymm (hj.maximal he.symm) (hk.maximal he)

theorem FrozenBelow.recover (hk : K.FrozenBelow) (hj : J.FrozenBelow)
    (he : K.envelope = J.envelope) :
    (∀ p, K.Projective p ↔ J.Projective p) ∧
    (∀ i, K.lower i < K.upper i ↔ J.lower i < J.upper i) ∧
    (K.Stable ↔ J.Stable) ∧ (K.Solved ↔ J.Solved) := by
  have hr := hk.equality hj he
  have h (p : ℝ[X]) : K.Projective p ↔ J.Projective p :=
    ⟨projective_antitone he.symm hr.ge, projective_antitone he hr.le⟩
  refine ⟨h, ?_, ?_, solved_of_spread he hr.le, solved_of_spread he.symm hr.ge⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
      have hl (A : RawBox n) : A.lower (Fin.last n) < A.upper (Fin.last n) ↔
          1 < A.spread := (one_lt_div (A.positive _)).symm
      rw [hl, hl, hr]
    | cast j =>
      have hh (A : RawBox n) : A.lower j.castSucc < A.upper j.castSucc ↔
          A.upper j.castSucc ≠ A.lower j.castSucc :=
        (lt_iff_le_and_ne.trans (and_iff_right (A.ordered _))).trans ne_comm
      rw [hh, hh]
      exact not_congr (by rw [K.frozen_iff, J.frozen_iff, he, hr])
  · rw [stable_iff_projective, stable_iff_projective]
    exact ⟨fun hs p hp ↦ hs p ((h p).mpr hp), fun hs p hp ↦ hs p ((h p).mp hp)⟩

end SPR.General.WideBoxes.RawBox
