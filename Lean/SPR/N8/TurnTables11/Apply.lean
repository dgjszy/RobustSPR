import SPR.N8.TurnTables11.Check
import SPR.N8.TurnTables11.Intervals

/-!
# Complete coverage of the admissible short and long intervals
-/

namespace SPR.N8.TurnTables11

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


open RateTables12 BandTables12

variable {C U w m : ℝ} (hu : 0 ≤ U) (hu' : U ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hm : 0 ≤ m) (hm' : m < 7 / 10)
include hu hu' hw hw' hm hm'

/-- The short price comparison, including both median cuts. -/
theorem short_nonneg (a : Bool) (hc : 0 ≤ C) (hc' : C < 4 / 5) :
    0 ≤ short a C U w m := by
  rw [← first_eval]
  apply bounded (i := 0) (a := 4) (b := 5) _ (by norm_num)
    (by simpa [vec] using hc) (by norm_num [vec];linarith only [hc'])
  intro C' hc₀
  rw [update0]
  obtain ⟨u, h₁, h₂⟩ := halves hu hu'
  apply restore (i := 1) (a := u.toNat) (b := 2) (by norm_num) _
    (by simpa [vec] using h₁) (by simpa [vec] using h₂)
  intro U' hu₀
  rw [update1]
  cases u
  · apply restore (i := 2) (a := 0) (b := 1) (by norm_num) _
      (by simpa [vec] using hw) (by simpa [vec] using hw')
    intro w' hw₀
    rw [update2]
    apply bounded (i := 3) (a := 7) (b := 10) _ (by norm_num)
      (by simpa [vec] using hm) (by norm_num [vec];linarith only [hm'])
    intro m' hm₀
    rw [update3]
    exact orthant_spec (short_checked a false false) _ (point_pos hc₀ hu₀ hw₀ hm₀ le_rfl)
  · obtain ⟨t, h₃, h₄⟩ := halves hw hw'
    apply restore (i := 2) (a := t.toNat) (b := 2) (by norm_num) _
      (by simpa [vec] using h₃) (by simpa [vec] using h₄)
    intro w' hw₀
    rw [update2]
    apply bounded (i := 3) (a := 7) (b := 10) _ (by norm_num)
      (by simpa [vec] using hm) (by norm_num [vec];linarith only [hm'])
    intro m' hm₀
    rw [update3]
    exact orthant_spec (short_checked a true t) _ (point_pos hc₀ hu₀ hw₀ hm₀ le_rfl)

/-- The long price comparison includes C = 4/5. -/
theorem long_nonneg (a : Bool) (hc : 4 / 5 ≤ C) :
    0 ≤ long a C U w m := by
  rw [← second_eval]
  apply unbounded _ (by simpa [vec] using hc)
  intro C' hc₀
  rw [update0]
  apply restore (i := 1) (a := 0) (b := 1) (by norm_num) _
    (by simpa [vec] using hu) (by simpa [vec] using hu')
  intro U' hu₀
  rw [update1]
  apply restore (i := 2) (a := 0) (b := 1) (by norm_num) _
    (by simpa [vec] using hw) (by simpa [vec] using hw')
  intro w' hw₀
  rw [update2]
  apply bounded (i := 3) (a := 7) (b := 10) _ (by norm_num)
    (by simpa [vec] using hm) (by norm_num [vec];linarith only [hm'])
  intro m' hm₀
  rw [update3]
  exact orthant_spec (long_checked a) _ (point_pos hc₀ hu₀ hw₀ hm₀ le_rfl)

end
end SPR.N8.TurnTables11
