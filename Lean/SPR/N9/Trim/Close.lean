import SPR.N9.Trim.Exact
import SPR.N9.Splice.Generic

/-!
# Global selection with all five positive charts on the same full-degree model
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

/-- No derivative of the contact points as the input varies is used. -/
theorem choose (R : Realization K b d) (hp : d.chart = .positive)
    (hw : ∀ j, K.lower j < K.upper j) : ∃ p, Realized p := by
  obtain ⟨c,hc,hl,δ,hδ,hf⟩ := slack Finish66.exclusion R hp hw
  obtain ⟨y,hy,hg⟩ := Splice.generic (family R.ref hw) hδ
  obtain ⟨h,hfail⟩ := hf y hy
  obtain ⟨J,g,u,hu,he⟩ := select R hp hw h hc hl hfail hg
  obtain ⟨hz,ht⟩ := marked u
  exact ⟨_,J,g,u,hu,rfl,hz,he ht⟩

def Witness (d : Pattern) : Prop :=
  Physical d ∧ (d.chart = .positive → Realized d)

abbrev remaining := Finish66.remaining

/-- Conditional on failure, select one complete limiting run for all positive
words, retaining both one-ended charts and their actual physical data. -/
theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Witness d := by
  constructor
  · intro hf
    obtain ⟨J,hw,f,p,hp,⟨R⟩⟩ := Finish66.exclusion.global_iff.mp hf
    by_cases hc : p.chart = .positive
    · obtain ⟨q,hq⟩ := choose R hc hw
      exact ⟨q,hq.member,hq.physical,fun _ ↦ hq⟩
    have hn : p ≠ EndPair.word := fun he ↦ hc (by rw [he]; rfl)
    exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true hn⟩,⟨_,_,⟨R⟩⟩,fun h ↦ (hc h).elim⟩
  rintro ⟨p,_,⟨J,f,⟨R⟩⟩,_⟩
  intro h
  exact R.support.failure R.ref (h _ R.ref.stable)

/-- Each positive candidate now supplies the same static data as a spanning one. -/
theorem Witness.model (h : Witness d) (hp : d.chart = .positive) : Nonempty (Model d) :=
  (h.2 hp).model

theorem Witness.old (h : Witness d) : Limit.Witness d := by
  refine ⟨h.1,fun hs ↦ h.model ?_⟩
  simp [spans] at hs
  tauto

end
end SPR.N9.Trim
