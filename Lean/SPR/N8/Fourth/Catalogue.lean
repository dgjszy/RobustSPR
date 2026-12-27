import SPR.N8.Fourth.Witness
import SPR.N8.Horizontal.Catalogue

/-!
# Fourth-cell exclusion at either offset
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open General View
open Horizontal (Pattern)

/-- The two possible offsets and the two directions are tested separately. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (o : Bool) (m : ℕ) : Bool :=
  let i := fun j => Early.position k (m+j)
  decide (Pattern k c.1 c.2 o (i 0) (i 1) (i 2) (i 3) (i 6) (i 7) ∧
    cell k c.1 c.2 o (i 4) = 4 ∧ cell k c.1 c.2 o (i 5) = 4 ∧
    source k c.1 c.2 o (i 4) = 3 ∧ source k c.1 c.2 o (i 5) = 5)

def keep (k : PhaseChart) (c : ℕ × ℕ) :=
  !(test k c false 0 || test k c false 1 || test k c true 0 || test k c true 1)

theorem rejected {K : Box 8} (W : Witness K) : keep W.chart W.cuts = true := by
  have he (o : Bool) (m : ℕ) : test W.chart W.cuts o m = false := by
    apply decide_eq_false
    rintro ⟨h,h₁,h₂,h₃,h₄⟩
    exact Fourth.impossible ⟨h.1,h.2.1⟩ h h₁ h₂ h₃ h₄
  simp only [keep,he]
  rfl

def negative := Horizontal.negative.filter (keep .negative)
def positive := Horizontal.positive.filter (keep .positive)

/-- The two lists use different quantifiers on witnesses. -/
theorem lists :
    negative = [(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),
      (3,7),(3,8),(3,9)] ∧
    positive = [(0,8),(1,8),(2,6),(2,7),(2,8),(3,6),
      (3,7),(3,8),(4,6),(4,7),(4,8)] := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Horizontal.negative) : W.cuts ∈ negative := by
  have h := rejected W
  rw [hn] at h
  exact List.mem_filter.mpr ⟨hc,h⟩

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Horizontal.positive) :
    u.cuts ∈ positive := by
  have h := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at h
  exact List.mem_filter.mpr ⟨hc,h⟩

end
end SPR.N8.Fourth
