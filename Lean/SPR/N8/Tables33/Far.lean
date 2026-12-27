import SPR.N8.Tables33.Domains

/-!
# Coverage after the first normalized distance reaches one
-/

namespace SPR.N8.Tables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

namespace Region

open Panel

variable {z D m : ℝ} (R : Region z D m)

include R

private theorem span : ∃ w : ℝ, 0 ≤ w ∧ w / (1 + w) = m := by
  have h := sub_pos.mpr R.m1
  refine ⟨m / (1 - m), div_nonneg R.mp.le h.le, ?_⟩
  have hm := R.mp
  field_simp
  ring

theorem middle (hz : 1 ≤ z) (hz' : z < 7 / 4) : F.InChart z D m := by
  have hp := R.zp
  have hm := R.mp
  have h : 0 < 7 - 4 * z := by linarith
  have h₁ : 0 ≤ 4 * z - 4 := by linarith
  have hr : 0 ≤ (4 * z - 4) / (7 - 4 * z) := by positivity
  have hd := sub_nonneg.mpr R.ds.le
  obtain ⟨w, hw, he⟩ := R.span
  refine enter F hr hd hw hm.le (.inl hp) ?_ he ?_
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring

theorem far (hz : 7 / 4 ≤ z) (hz' : z < 3) :
    (D < 1 ∧ G.InChart z D m) ∨ (1 ≤ D ∧ H.InChart z D m) := by
  have h : 0 < 12 - 4 * z := by linarith
  have h₁ : 0 ≤ 4 * z - 7 := by linarith
  have hr : 0 ≤ (4 * z - 7) / (12 - 4 * z) := by positivity
  have ha : (7 + 12 * ((4 * z - 7) / (12 - 4 * z))) /
      (4 + 4 * ((4 * z - 7) / (12 - 4 * z))) = z := by
    field_simp
    ring
  obtain ⟨w, hw, he⟩ := R.span
  rcases lt_or_ge D 1 with hd|hd
  · have hs := sub_pos.mpr hd
    refine .inl ⟨hd, enter G hr (div_nonneg R.dp.le hs.le) hw R.mp.le (.inl R.zp) ha he ?_⟩
    dsimp only
    have hp := R.dp
    field_simp
    ring
  · exact .inr ⟨hd, enter H hr (sub_nonneg.mpr hd) hw R.mp.le (.inl R.zp) ha he
      (by dsimp only; ring)⟩

theorem endChart (hz : 3 ≤ z) : I.InChart z D m := by
  obtain ⟨w, hw, he⟩ := R.span
  exact enter I (sub_nonneg.mpr hz) R.dp.le hw R.mp.le (.inl R.zp)
    (by dsimp only; ring) he rfl

end Region

end
end SPR.N8.Tables33
