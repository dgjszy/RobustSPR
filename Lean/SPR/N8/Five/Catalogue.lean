import SPR.N8.Five.Parabola
import SPR.N8.Five.Filter

/-!
# Removing both direct endings 56 while preserving the repeated-word condition
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open General View

/-- The first projection removes two positive words. -/
def positive := Stack.positive.filter (fun c => !(test .positive c false false))

theorem lists :
    positive = [(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(4,8)] := by decide +kernel

theorem rejected {K : Box 8} (W : Witness K) : test W.chart W.cuts false false = false := by
  apply decide_eq_false
  intro h
  obtain ⟨B,_,he,ht⟩ := actual (W := W) ⟨h.1,h.2.1⟩ h
  apply B.direct ht
  rw [he]
  exact evenWidth_degree K

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Stack.positive) :
    u.cuts ∈ positive := by
  have he := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at he
  exact List.mem_filter.mpr ⟨hc,by simp [he]⟩

end
end SPR.N8.Five
