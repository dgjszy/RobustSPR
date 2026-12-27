import SPR.N8.Central.Tangent

/-!
# Spacing from the two-pole quotient

The term at n has multiplicity one. Each of its two left arguments
lies before u, so its change fits the same common slope bound.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle

variable {r a b s u v h l n x y : ℝ}

theorem outer_pos (ha : a < v) (hh : v < h) (hl : v < l) (hn : v < n) :
    0 < outer v h l n a :=
  add_pos (add_pos (sub_pos.mpr (gap_lt ha hh)) (sub_pos.mpr (gap_lt ha hl)))
    (gap_pos (ha.trans hn))

theorem outer_change (hab : a < b) (hb : b < u) (hu : u < v)
    (hh : v < h) (hl : v < l) (hn : v < n) :
    outer v h l n b - outer v h l n a ≤
      (b - a) * (gap u a * outer v h l n b + gap u b * outer v h l n a) := by
  have h₁ := hb.trans (hu.trans hn)
  have h₂ := mul_le_mul_of_nonneg_right (gap_lt (hab.trans hb) (hu.trans hn)).le
    (gap_pos h₁).le
  have h₃ := mul_pos (gap_pos hb) (gap_pos (hab.trans h₁))
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans (le_add_of_nonneg_right h₃.le))
    (sub_nonneg.mpr hab.le)
  unfold outer
  linarith only [Middle.change hab h₁,h₄,difference hab hb hu hh,difference hab hb hu hl]

/-- A large residue controls the sum of the two lengths to u. -/
theorem forced_length {p E : ℝ[X]} (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hv : 0 ≤ J p n) (hw : Width E)
    (hr : 0 < r) (ha : r < a) (hab : a < b) (hb : b < s) (hs : s < u)
    (hu : u < v) (hx : v < x) (hy : x < y) (hh : y < h) (hl : h < l) (hn : y < n)
    (h₁ : 0 < Z p r n a) (h₂ : 0 < Z p r n b)
    (h₃ : (x - r) * (y - r) * (y - r) < U p r n) (h₄ : Z p r n y < Z p r n x)
    (ea : gap s a = 2 * gap u a + outer v h l n a + negSlope p r n a + Middle.slope E a)
    (eb : gap s b = 2 * gap u b + outer v h l n b + negSlope p r n b + Middle.slope E b) :
    r < (u - s) + (u - b) := by
  have h₅ := hx.trans hy
  have h₆ := h₅.trans hh
  have h₇ := h₅.trans hn
  have h₈ := hb.trans hs
  have h₉ := h₈.trans hu
  obtain ⟨ma,mb,mc⟩ := decreasing hd hp hv ha hab (h₉.trans hx) hy hn h₁ h₂ h₃ h₄
  obtain ⟨l₁,l₂⟩ := spacing_of_change hw (hr.trans ha) hab hb hs
    (outer_pos (hab.trans h₉) h₆ (h₆.trans hl) h₇)
    (outer_pos h₉ h₆ (h₆.trans hl) h₇)
    (outer_change hab h₈ hu h₆ (h₆.trans hl) h₇) ma mb mc ea eb
  linarith only [l₁,l₂,ha]

end
end SPR.N8.Central
