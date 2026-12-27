import SPR.N8.BandTables12.Point
import SPR.N8.BandTables12.Check

/-!
# Coverage of the closed price bands
-/

namespace SPR.N8.BandTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


open RateTables12 Series

theorem check4_spec {e : Expr} (h : check4 e = true) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ value x e := by
  simp only [check4, List.all_eq_true] at h
  rw [← slices_spec x 4]
  exact slice_nonneg (hx 4) (fun a ha => orthant_spec (h a ha) x hx)

theorem near_nonneg (hi r : Bool) {b y z x u : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : (r.toNat : ℝ) ≤ 2 * u)
    (hu' : 2 * u ≤ (r.toNat : ℝ) + 1) : 0 ≤ near hi r b y z x u := by
  rw [← first_eval]
  apply restore (i := 0) (a := 0) (b := 1) (by norm_num) _
    (by simpa [vec] using hb) (by simpa [vec] using hb')
  intro b' hb₀
  rw [update0]
  apply restore (i := 2) (a := 0) (b := 1) (by norm_num) _
    (by simpa [vec] using hz) (by simpa [vec] using hz')
  intro z' hz₀
  rw [update2]
  apply restore (i := 3) (a := 0) (b := 1) (by norm_num) _
    (by simpa [vec] using hx) (by simpa [vec] using hx')
  intro x' hx₀
  rw [update3]
  apply restore (i := 4) (a := r.toNat) (b := 2) (by norm_num) _
    (by simpa [vec] using hu) (by simpa [vec] using hu')
  intro u' hu₀
  rw [update4]
  exact check4_spec (near_checked hi r) _ (point_pos hb₀ hy hz₀ hx₀ hu₀)

/-- The extra cut at z=1/2 keeps both middle coefficients nonnegative
without requiring a separate discriminant argument. -/
theorem far_nonneg (l r : Bool) {y E z w : ℝ} (hy : 0 ≤ y) (he : 0 ≤ E)
    (hz : 0 ≤ z) (hz' : l = false → z ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 ≤ far l r y E z w := by
  rw [← second_eval]
  apply restore (i := 3) (a := 0) (b := 1) (by norm_num) _
    (by simpa [vec] using hw) (by simpa [vec] using hw')
  intro w' hw₀
  rw [update3]
  cases l
  · obtain ⟨h, hh, hh'⟩ : ∃ h : Bool, (h.toNat : ℝ) ≤ 2 * z ∧ 2 * z ≤ (h.toNat : ℝ) + 1 := by
      have h₁ := hz' rfl
      rcases le_total (2 * z) 1 with h|h
      · exact ⟨false, by norm_num;linarith, by norm_num;linarith⟩
      · exact ⟨true, by norm_num;linarith, by norm_num;linarith⟩
    apply restore (i := 2) (a := h.toNat) (b := 2) (by norm_num) _
      (by simpa [vec] using hh) (by simpa [vec] using hh')
    intro z' hz₀
    rw [update2]
    exact orthant_spec (far_checked false r h) _ (point_pos hy he hz₀ hw₀ le_rfl)
  · exact orthant_spec (far_checked true r false) _ (point_pos hy he hz hw₀ le_rfl)

end
end SPR.N8.BandTables12
