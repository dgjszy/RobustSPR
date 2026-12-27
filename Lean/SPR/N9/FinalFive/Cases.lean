import SPR.N9.LastSeven.Inventory
import SPR.N9.Single.Extract
import SPR.N9.FreePin.Extract

/-!
# Use genuine full-width realizations in the two remaining end families
-/
namespace SPR.N9.FinalFive
noncomputable section

open SPR.General Polynomial

def atSingle (d : Pattern) := Single.direct d ∨ Single.reciprocal d
def atFree (d : Pattern) := FreePin.direct d ∨ FreePin.reciprocal d

def split (d : Pattern) : Bool :=
  if d.chart = .positive then
    decide (d = Limit.last ∨ d = EndPair.word ∨ d = Crossing.word ∨
      d = TwinSlide.word ∨ d = LastSeven.word)
  else Single.direct d || Single.reciprocal d || FreePin.direct d || FreePin.reciprocal d

set_option maxHeartbeats 48000000 in
-- Recompute all physical filters once, including the positive charts which
-- have a limiting exclusion but no separate physical exclusion.
/-- These are physical candidates before passing to a limiting sequence. -/
theorem all_cases : Coupled.exclusion.remaining.all split = true := by decide +kernel

theorem tested {d : Pattern} (w : Limit.Physical d) : split d = true := by
  obtain ⟨K,g,⟨R⟩⟩ := w
  exact List.all_eq_true.mp all_cases d (Coupled.exclusion.mem R)

/-- Every selected positive run, even one chosen independently of the
list of five witnesses, has the sole positive word. -/
theorem forced {d : Pattern} (h : Trim.Realized d) : d = Limit.last := by
  have hp : d.chart = .positive := by
    obtain ⟨K,g,u,_,rfl,_⟩ := h
    exact u.positive
  have he := tested h.physical
  rw [split,if_pos hp,decide_eq_true_eq] at he
  have hw : Trim.Witness d := ⟨h.physical,fun _ => h⟩
  rcases he with h | rfl | rfl | rfl | rfl
  · exact h
  · exact (EndPair.reject hw.old).elim
  · exact (Crossing.reject hw).elim
  · exact (TwinSlide.reject hw).elim
  · exact (LastSeven.reject hw).elim

def Actual (f : Pattern → Prop) : Prop :=
  ∃ (K : Box 9) (g : ℝ[X]) (d : Pattern), (∀ j, K.lower j < K.upper j) ∧
    f d ∧ Nonempty (Realization K g d)

/-- Only the two one-ended cases use the actual full-width box. In the
positive case the selected run can change the initial physical pattern. -/
theorem trichotomy :
    ¬ SPR.General.P 9 ↔ Trim.Realized Limit.last ∨ Actual atSingle ∨ Actual atFree := by
  constructor
  · intro hf
    obtain ⟨K,hw,g,d,hd,⟨R⟩⟩ := Coupled.exclusion.global_iff.mp hf
    by_cases hc : d.chart = .positive
    · obtain ⟨q,hq⟩ := Trim.choose R hc hw
      exact Or.inl (forced hq ▸ hq)
    have he := List.all_eq_true.mp all_cases d hd
    simp only [split,if_neg hc,Bool.or_eq_true] at he
    right
    rcases he with (h | h) | h
    · exact Or.inl ⟨K,g,d,hw,h,⟨R⟩⟩
    · exact Or.inr ⟨K,g,d,hw,Or.inl h,⟨R⟩⟩
    · exact Or.inr ⟨K,g,d,hw,Or.inr h,⟨R⟩⟩
  intro h
  suffices ∃ d, Limit.Physical d by
    obtain ⟨_,_,_,⟨R⟩⟩ := this
    exact fun hs => R.support.failure R.ref (hs _ R.ref.stable)
  rcases h with h | ⟨K,g,d,_,_,hr⟩ | ⟨K,g,d,_,_,hr⟩
  · exact ⟨_,h.physical⟩
  · exact ⟨d,K,g,hr⟩
  · exact ⟨d,K,g,hr⟩

end
end SPR.N9.FinalFive
