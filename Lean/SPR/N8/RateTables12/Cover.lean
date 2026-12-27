import SPR.N8.RateTables12.Bands

/-!
# Exhausting the bands of Z and eZ
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


namespace Limits

variable {Z e b : ℝ} (L : Limits Z e b)
include L

theorem cover : ∃ p : Chart, ∃ r y w, p.Covers Z e b r y w := by
  have hz := L.zp
  have hd : 0 < Z * (1 + Z) := by positivity
  rcases lt_or_ge Z (4 / 5) with h₀|h₀
  · obtain ⟨r, hr, he⟩ := L.bandA h₀
    refine ⟨.A, r, e, _, hr, L.ep.le, L.e1, L.wa, he, ?_, rfl⟩
    exact (div_eq_iff hd.ne').mpr (by ring)
  have hw : (31 - 11 * Z + (16 * b - (31 - 11 * Z))) / 16=b := by ring
  rcases lt_or_ge Z 1 with h₁|h₁
  · obtain ⟨r, hr, he⟩ := bandB h₀ h₁
    exact ⟨.B, r, e, _, hr, L.ep.le, L.e1, L.wb, he, hw, rfl⟩
  have hp := mul_pos L.ep L.zp
  have hs := mul_div_cancel_right₀ e L.zp.ne'
  rcases lt_or_ge Z (6 / 5) with h₂|h₂
  · obtain ⟨r, hr, he⟩ := bandC h₁ h₂
    rcases lt_or_ge (e * Z) 1 with h|h
    · exact ⟨.C, r, e * Z, _, hr, hp.le, h, L.wb, he, hw, hs⟩
    obtain ⟨hy, hy', hg⟩ := L.y_upper h
    exact ⟨.D, r, _, _, hr, hy, hy', L.wb, he, hw, (congrArg (·/Z) hg).trans hs⟩
  let r := 5 * Z - 6
  have hr : 0 ≤ r := by unfold r;linarith only [h₂]
  have he : (6 + r) / 5=Z := by unfold r;ring
  have hx : (Z * (1 + Z) + e * Z + (b * (Z * (1 + Z)) - (Z * (1 + Z) + e * Z))) / (Z * (1 + Z))=b :=
    (div_eq_iff hd.ne').mpr (by ring)
  rcases lt_or_ge (e * Z) 1 with h|h
  · exact ⟨.E, r, e * Z, _, hr, hp.le, h, L.wc, he, hx, hs⟩
  obtain ⟨hy, hy', hg⟩ := L.y_upper h
  refine ⟨.F, r, _, _, hr, hy, hy', L.wc, he, ?_, (congrArg (·/Z) hg).trans hs⟩
  simp only [hg]
  exact hx

/-- Both possible upper bounds on the price cannot be strictly violated. -/
theorem alternative {t s T : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hs' : s < 1)
    (hT : 0 ≤ T) (hT' : T < 1) :
    ∃ q : Bool, 0 ≤ expression q Z e b t s T := by
  obtain ⟨p, r, y, w, h⟩ := L.cover
  exact ⟨p.upper, Chart.enter L.zp ht hs hs' hT hT' h⟩

end Limits

end
end SPR.N8.RateTables12
