import SPR.N8.GainTables33.Enter
import SPR.N8.GainTables33.CheckA
import SPR.N8.GainTables33.CheckB
import SPR.N8.GainTables33.CheckC
import SPR.N8.GainTables33.CheckD
import SPR.N8.GainTables33.CheckE

/-!
# Completeness at all three cuts including the quadratic boundary
-/

namespace SPR.N8.GainTables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


namespace Panel

variable {z D : ℝ}

theorem c (hz : 0 < z) (hu : 1 / 3 ≤ z) (hz' : z < 1) (hd : 0 < D)
    (he : (2 + z) * D < 1) : C.InChart z D := by
  have hr : 0 ≤ 3 * z - 1 := by linarith
  have ht : 0 < 3 - 3 * z := by linarith
  have ha := div_nonneg hr ht.le
  have hb := div_pos (mul_pos (by positivity : 0 < 2 + z) hd) (sub_pos.mpr he)
  refine enter C ha hb.le hz ?_ ?_
  · dsimp only
    rw [div_eq_iff (by positivity : 0 < 3 + 3 * ((3 * z - 1) / (3 - 3 * z))).ne']
    have hl := sub_pos.mpr hz'
    field_simp
    try field_simp
    ring
  · dsimp only
    have hp := sub_pos.mpr he
    rw [div_eq_iff (by positivity : 0 < (2 + z) * (1 + (2 + z) * D / (1 - (2 + z) * D))).ne']
    field_simp
    ring

theorem edge (hz : 0 < z) (hu : 1 / 3 ≤ z) (hc : z + D < 1)
    (hd : 1 ≤ (2 + z) * D) : Panel.D.InChart z D := by
  have h : z < 2 / 3 := by
    have h₀ := mul_lt_mul_of_pos_left hc (by positivity : 0 < 2 + z)
    nlinarith only [h₀, hd, sq_nonneg (3 * z - 2)]
  obtain ⟨d, h₁, h₂⟩ := higher hz hd
  have hr : 0 ≤ 3 * z - 1 := by linarith
  have ht : 0 < 2 - 3 * z := by linarith
  have ha := div_nonneg hr ht.le
  apply enter Panel.D ha h₁ hz _ h₂
  dsimp only
  field_simp
  ring

theorem e (hz : 0 < z) (hu : z < 1 / 3) (hd : 1 ≤ (2 + z) * D) :
    E.InChart z D := by
  obtain ⟨d, h₁, h₂⟩ := higher hz hd
  obtain ⟨r, hr, h₃⟩ := left hz hu
  exact enter E hr h₁ hz h₃ h₂

theorem verified (p : Panel) : p.Verified := by
  cases p
  · exact verifiedA
  · exact verifiedB
  · exact verifiedC
  · exact verifiedD
  · exact verifiedE

end Panel

end
end SPR.N8.GainTables33
