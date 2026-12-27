import SPR.N8.Vertical.Witness
import SPR.N8.Fourth.Catalogue

/-!
# Testing 22334566 in the reversed orientation
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General View

/-- The two possible offsets use the same actual chart. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (m : ℕ) : Bool :=
  let i := fun j => Early.position k (m+j)
  decide (Pattern k c.1 c.2 (i 0) (i 1) (i 2) (i 3) (i 6) (i 7) ∧
    cell k c.1 c.2 true (i 4) = 4 ∧ cell k c.1 c.2 true (i 5) = 5 ∧
    source k c.1 c.2 true (i 4) = 3 ∧ source k c.1 c.2 true (i 5) = 6)

def keep (k : PhaseChart) (c : ℕ × ℕ) :=
  !(test k c 0 || test k c 1)

theorem rejected {K : Box 8} (W : Witness K) : keep W.chart W.cuts = true := by
  have he (m : ℕ) : test W.chart W.cuts m = false := by
    apply decide_eq_false
    rintro ⟨h,h₁,h₂,h₃,h₄⟩
    exact Vertical.impossible ⟨h.1,h.2.1⟩ h h₁ h₂ h₃ h₄
  simp only [keep,he]
  rfl

def negative := Fourth.negative.filter (keep .negative)
def positive := Fourth.positive.filter (keep .positive)

/-- The two lists use different quantifiers on witnesses. -/
theorem lists :
    negative = [(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),
      (3,7)] ∧
    positive = [(0,8),(1,8),(2,6),(2,7),(2,8),(3,6),
      (3,7),(3,8),(4,6),(4,7),(4,8)] := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Fourth.negative) : W.cuts ∈ negative := by
  have h := rejected W
  rw [hn] at h
  exact List.mem_filter.mpr ⟨hc,h⟩

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Fourth.positive) :
    u.cuts ∈ positive := by
  have h := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at h
  exact List.mem_filter.mpr ⟨hc,h⟩

end
end SPR.N8.Vertical

