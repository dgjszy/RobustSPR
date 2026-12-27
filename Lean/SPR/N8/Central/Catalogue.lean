import SPR.N8.Central.Both
import SPR.N8.Chord.Catalogue

/-!
# Removing both occurrences of the block of four pairs

In the negative-first list the block starts immediately. In the repeated
positive-first list it starts at the second row of the same witness.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General

/-- Test eight particular positions in both readings. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (s : ℕ) : Bool :=
  let i := fun j => Early.position k (s+j)
  decide (Pattern k c.1 c.2 false (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) ∧
    Pattern k c.1 c.2 true (i 7).rev (i 6).rev (i 5).rev (i 4).rev (i 3).rev (i 2).rev)

theorem rejected {K : Box 8} (W : Witness K) (s : ℕ) : test W.chart W.cuts s = false := by
  apply decide_eq_false
  rintro ⟨hf,hr⟩
  exact no_four W _ _ _ _ _ _ _ _ hf hr

def negative := Back.negative.filter fun c => !(test .negative c 0)
def positive := repeatedCuts.filter fun c => !(test .positive c 1)

theorem lists :
    negative = [(0,3),(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),
      (3,7),(3,8),(3,9),(4,8),(5,8),(6,8),(7,8),(9,9)] ∧
    positive = [(0,0),(0,8),(1,2),(1,3),(1,4),(1,8),(2,6),(2,7),(2,8),(3,6),
      (3,7),(3,8),(4,6),(4,7),(4,8),(6,9)] := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Back.negative) : W.cuts ∈ negative := by
  have h := rejected W 0
  rw [hn] at h
  exact List.mem_filter.mpr ⟨hc,by simp [h]⟩

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ repeatedCuts) :
    u.cuts ∈ positive := by
  have h := rejected (u.s 0).witness 1
  rw [u.chart,u.repeated] at h
  exact List.mem_filter.mpr ⟨hc,by simp [h]⟩

end
end SPR.N8.Central
