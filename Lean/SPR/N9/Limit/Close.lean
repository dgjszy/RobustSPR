import SPR.N9.Limit.Model

/-!
# A global one-way reduction to static algebraic models on the lower-constant face
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- An original physical realization. It always implies failure, also for
a box with some singleton coefficients. -/
def Physical (d : Pattern) : Prop :=
  ∃ (J : Box 9) (f : ℝ[X]), Nonempty (Realization J f d)

theorem Run.physical (u : Run K b) : Physical u.d := by
  rw [← u.repeats 0]
  exact ⟨_,_,⟨(u.s 0).R⟩⟩

/-- The two ends of the cell list make the limiting weak degree and
constant exact. This test has no role in the earlier selection of a run. -/
def spans (d : Pattern) : Bool :=
  d.chart == Chart.positive && d.cell 0 == 0 && d.cell 9 == 8

/-- Require the extra static model only in the spanning positive chart.
It may come from a different realization of the same pattern. -/
def Witness (d : Pattern) : Prop := Physical d ∧ (spans d → Nonempty (Model d))

/-- The selection may change the word. It always yields one of the actual
survivors, with no use of smooth dependence or a transversality hypothesis. -/
theorem criterion (E : Exclusion) :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ E.remaining, Witness d := by
  constructor
  · intro hf
    obtain ⟨J,hw,f,p,hp,⟨R⟩⟩ := E.global_iff.mp hf
    by_cases hc : p.chart = .positive
    · obtain ⟨u,_⟩ := Run.select R hc
      refine ⟨u.d,u.mem E,u.physical,fun h ↦ ?_⟩
      have hs : u.d.cell 0 = 0 ∧ u.d.cell 9 = 8 := by simpa [spans,u.positive] using h
      have hu : u.Wide := ⟨hs.1,u.full_degree hs.2⟩
      exact ⟨u.model hu hw⟩
    refine ⟨p,hp,⟨_,_,⟨R⟩⟩,fun h ↦ ?_⟩
    simp [spans,hc] at h
  rintro ⟨p,_,⟨J,f,⟨R⟩⟩,_⟩
  intro h
  exact R.support.failure R.ref (h _ R.ref.stable)

/-- The palindromic word in the physical direction. -/
def last : Pattern := ⟨.positive,2,5,8⟩

theorem last_digits :
    (List.range 10).map last.cell = [0,1,2,3,3,5,5,6,7,8] := by decide +kernel

theorem last_model (E : Exclusion) (hf : ¬ SPR.General.P 9)
    (ho : ∀ d ∈ E.remaining, d ≠ last → ¬ Witness d) : Nonempty (Model last) := by
  obtain ⟨p,hp,hw⟩ := (criterion E).mp hf
  have he : p = last := Classical.byContradiction fun hn ↦ ho p hp hn hw
  subst p
  exact hw.2 (by decide)

set_option maxHeartbeats 12000000 in
-- Count only the cases with a certified full pair of outer cells.
theorem count : (Return.exclusion.remaining.filter spans).length = 16 := by decide +kernel
end
end SPR.N9.Limit

