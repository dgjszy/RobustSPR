import SPR.N8.Stack.Exclude
import SPR.N8.Vertical.Catalogue

/-!
# Testing the two extensions of 223344 in both orientations
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General View

/-- The two possible offsets use the same actual chart. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (m : ℕ) (o : Bool) : Bool :=
  let i := fun j => Early.position k (m+j)
  decide (Central.Pattern k c.1 c.2 o (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) ∧
    Ends k c.1 c.2 o (i 5) (i 6) (i 7))

def keep (k : PhaseChart) (c : ℕ × ℕ) :=
  !(test k c 0 false || test k c 1 false || test k c 0 true || test k c 1 true)

theorem rejected {K : Box 8} (W : Witness K) : keep W.chart W.cuts = true := by
  have he (m : ℕ) (o : Bool) : test W.chart W.cuts m o = false := by
    apply decide_eq_false
    rintro ⟨h,e⟩
    exact impossible ⟨h.1,h.2.1⟩ h e
  simp only [keep,he]
  rfl

def negative := Vertical.negative.filter (keep .negative)
def positive := Vertical.positive.filter (keep .positive)

/-- The two lists use different quantifiers on witnesses. -/
theorem lists :
    negative = [(1,7),(2,7),(3,7)] ∧
    positive = [(2,6),(2,7),(2,8),(3,6),
      (3,7),(3,8),(4,6),(4,7),(4,8)] := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Vertical.negative) : W.cuts ∈ negative := by
  have h := rejected W
  rw [hn] at h
  exact List.mem_filter.mpr ⟨hc,h⟩

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Vertical.positive) :
    u.cuts ∈ positive := by
  have h := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at h
  exact List.mem_filter.mpr ⟨hc,h⟩

end
end SPR.N8.Stack


