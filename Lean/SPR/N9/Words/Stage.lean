import SPR.N9.Words.Table

/-!
# Sound removal of classes from the initial table

The exclusion proof is required on every physical realization of the
original box. This stronger condition also preserves the local criterion
for a prescribed weak numerator.
-/

namespace SPR.N9

open Polynomial SPR.General

/-- A sound Boolean rejection test for physical realizations. -/
structure Exclusion where
  test : Pattern → Bool
  reject : ∀ {K : Box 9} {b : ℝ[X]} {d : Pattern}, Realization K b d → test d → False

namespace Exclusion

variable (E F : Exclusion) {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- Union of two certified rejection tests. -/
def merge : Exclusion where
  test d := E.test d || F.test d
  reject R h := (Bool.or_eq_true_iff.mp h).elim (E.reject R) (F.reject R)

/-- Surviving cut patterns after the exclusions. -/
def remaining : List Pattern := initial.filter fun d ↦ !E.test d

theorem mem (R : Realization K b d) : d ∈ E.remaining := by
  rw [remaining,List.mem_filter,Bool.not_eq_true']
  exact ⟨mem_initial.mpr R.accepted,Bool.eq_false_iff.mpr (E.reject R)⟩

theorem local_iff (hs : K.Stable) (hb : b ≠ 0) (hd : b.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ¬ K.HasSPR ↔ ∃ d ∈ E.remaining, Nonempty (Realization K b d) := by
  rw [same_box_iff hs hb hd hw]
  constructor
  · rintro ⟨d,⟨R⟩⟩
    exact ⟨d,E.mem R,⟨R⟩⟩
  · rintro ⟨d,_,h⟩
    exact ⟨d,h⟩

theorem global_iff :
    ¬ P 9 ↔ ∃ K : Box 9, (∀ j, K.lower j < K.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ E.remaining ∧ Nonempty (Realization K b d) := by
  rw [pattern_iff]
  constructor
  · rintro ⟨K,hw,b,d,⟨R⟩⟩
    exact ⟨K,hw,b,d,E.mem R,⟨R⟩⟩
  · rintro ⟨K,hw,b,d,_,h⟩
    exact ⟨K,hw,b,d,h⟩

end Exclusion
end SPR.N9

