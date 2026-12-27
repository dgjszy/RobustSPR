import SPR.N8.Twin.Exclusion
import SPR.N8.Central.Catalogue

/-!
# Cuts left by the two quadratic pairs on each side
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open General View

/-- The same six-row test with either terminal condition. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (d : Bool) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 d (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) ∧
    (cell k c.1 c.2 d (i 8) = 7 ∨
      Central.Pattern k c.1 c.2 d (i 2) (i 3) (i 4) (i 5) (i 6) (i 7)))

theorem rejected {K : Box 8} (W : Witness K) (d : Bool) : test W.chart W.cuts d = false := by
  apply decide_eq_false
  rintro ⟨h,ht⟩
  exact impossible W h ht

def negative := Central.negative.filter fun c => !(test .negative c false)
def positive := Central.positive.filter fun c => !(test .positive c true)

/-- The two lists use different quantifiers on witnesses. -/
theorem lists :
    negative = [(0,3),(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),
      (3,7),(3,8),(3,9),(4,8),(5,8)] ∧
    positive = [(0,8),(1,4),(1,8),(2,6),(2,7),(2,8),(3,6),
      (3,7),(3,8),(4,6),(4,7),(4,8),(6,9)] := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Central.negative) : W.cuts ∈ negative := by
  have h := rejected W false
  rw [hn] at h
  exact List.mem_filter.mpr ⟨hc,by simp [h]⟩

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Central.positive) :
    u.cuts ∈ positive := by
  have h := rejected (u.s 0).witness true
  rw [u.chart,u.repeated] at h
  exact List.mem_filter.mpr ⟨hc,by simp [h]⟩

end
end SPR.N8.Twin
