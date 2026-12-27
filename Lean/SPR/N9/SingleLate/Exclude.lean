import SPR.N9.SingleLate.Iterate
import SPR.N9.WindowProof.Close

/-!
# Exclusion from a complete subdivision of the starting domain

The finite closure is separated from the real proof, so every
step of the transfer can be checked without executing a panel.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
theorem obstruct {c : Tile} {t : Layout} (hc : Blocked c) (h : Laws t)
    (f : SingleEnclosure.Box c t) : False := by
  induction hc with
  | leaf hp =>
    have hh := possible_of_fits h 5 (begin_at h f)
    exact Bool.noConfusion (hp.symm.trans hh)
  | branch i _ _ ih₁ ih₂ => exact (branch f i).elim ih₁ ih₂

theorem exclude (hc : Blocked start) (C : Pole44.Chart) (hs : C.row = 6) : False :=
  obstruct hc (physical C hs) (origin (physical C hs))

theorem impossible (hc : Blocked start) {d : Pattern} (hd : FinalFive.atSingle d)
    (hw : SPR.N9.Limit.Physical d) : False := by
  obtain ⟨K,g,⟨R⟩⟩ := hw
  rcases hd with h|h
  · obtain ⟨C,hs⟩ := Single.direct_chart R h
    exact exclude hc C hs
  obtain ⟨C,hs⟩ := Single.reciprocal_chart R h
  exact exclude hc C hs

theorem no_actual (hc : Blocked start) : ¬ FinalFive.Actual FinalFive.atSingle := by
  rintro ⟨K,g,d,_,hd,hr⟩
  exact impossible hc hd ⟨K,g,hr⟩

def remaining := WindowProof.remaining.filter fun d => !(Single.direct d || Single.reciprocal d)

/-- The exact reduced list, conditional here on coverage. -/
theorem criterion_of (hc : Blocked start) :
    ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [WindowProof.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,?_⟩,hw⟩
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
    constructor
    · exact Bool.eq_false_iff.mpr fun h => impossible hc (Or.inl h) hw.1
    exact Bool.eq_false_iff.mpr fun h => impossible hc (Or.inr h) hw.1
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

def tail : List (SPR.N9.Chart × List ℕ) :=
  [(.origin,[1,2,2,4,4,5,6,7,7]),(.infinity,[1,1,2,3,4,4,6,6,7])]

set_option maxHeartbeats 48000000 in
/-- Recompute the ordered table after the two Single orientations. -/
theorem witnesses : remaining.map EndPair.Inventory.entry = tail := by decide +kernel

theorem count : remaining.length = 2 := by
  rw [← List.length_map (f := EndPair.Inventory.entry),witnesses]
  decide

end SPR.N9.SingleLate
end
