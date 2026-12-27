import SPR.N8.Tables33.Interpret

/-!
# Coverage of all long ranges including common edges
-/

namespace SPR.N8.Tables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

/-- The only restrictions used in covering the long ranges.
The last strict comparison is the minimum odd root distance. -/
structure Region (z D m : ℝ) : Prop where
  zp : 0 < z
  mp : 0 < m
  m1 : m < 1
  long : 1 ≤ z + D
  ds : m / (1 + z + m) < D

namespace Region

open Panel

variable {z D m : ℝ} (R : Region z D m)

private theorem unit {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    0 ≤ x / (1 - x) ∧ x / (1 - x) / (1 + x / (1 - x)) = x := by
  have hh := sub_pos.mpr h
  refine ⟨by positivity, ?_⟩
  field_simp
  ring

private theorem two {x : ℝ} (hx : 0 ≤ x) (h : x < 2 / 5) :
    ∃ r : ℝ, 0 ≤ r ∧ 2 * r / (5 + 5 * r) = x := by
  have hh : 0 < 2 - 5 * x := by linarith
  refine ⟨5 * x / (2 - 5 * x), by positivity, ?_⟩
  field_simp
  ring

include R

theorem dp : 0 < D := (div_pos R.mp (add_pos (add_pos one_pos R.zp) R.mp)).trans R.ds

theorem ab (hz : z < 3 / 5) : A.InChart z D m ∧ B.InChart z D m := by
  have hp := R.zp
  have h : 0 < 3 - 5 * z := by linarith
  have hr : 0 ≤ 5 * z / (3 - 5 * z) := by positivity
  have hd : 0 ≤ D - (1 - z) := by linarith only [R.long]
  obtain ⟨hw, he⟩ := unit R.mp.le R.m1
  have ha : 3 * (5 * z / (3 - 5 * z)) / (5 + 5 * (5 * z / (3 - 5 * z))) = z := by
    field_simp
    ring
  have hc : 1 - z + (D - (1 - z)) = D := by ring
  exact ⟨enter A hr hd hw R.mp.le (.inl hp) ha he hc,
    enter B hr hd hw R.mp.le (.inl hp) ha he hc⟩

theorem cd (hz : 3 / 5 ≤ z) (he : z + m / (1 + z + m) < 1) :
    C.InChart z D m ∧ Panel.D.InChart z D m := by
  have hp := R.zp
  have hm := R.mp
  have ht : m < (1 - z) * (1 + z + m) :=
    (div_lt_iff₀ (by positivity)).mp (by linarith)
  have h : 0 < 1 - z := by
    exact pos_of_mul_pos_left (hm.trans ht) (by positivity)
  have h₁ : 0 ≤ 5 * z - 3 := by linarith
  have hr : 0 ≤ (5 * z - 3) / (5 * (1 - z)) := by positivity
  have hd : 0 ≤ D - (1 - z) := by linarith only [R.long]
  have hw' : 0 < 1 - z ^ 2 - z * m := by linarith only [ht]
  have hw : 0 ≤ z * m / (1 - z ^ 2 - z * m) := by positivity
  have ha : (3 + 5 * ((5 * z - 3) / (5 * (1 - z)))) /
      (5 + 5 * ((5 * z - 3) / (5 * (1 - z)))) = z := by
    field_simp
    ring
  have hb : (1 - z ^ 2) * (z * m / (1 - z ^ 2 - z * m)) /
      (z * (1 + z * m / (1 - z ^ 2 - z * m))) = m := by
    field_simp
    ring
  have hc : 1 - z + (D - (1 - z)) = D := by ring
  exact ⟨enter C hr hd hw hm.le (.inl hp) ha hb hc,
    enter Panel.D hr hd hw hm.le (.inl hp) ha hb hc⟩

theorem edge {s : ℝ} (hs : s = m / (1 + z + m)) (hz : z < 1) (he : 1 ≤ z + s) :
    E.InChart (z + s - 1) (D - s) s := by
  have h := R.zp
  have h' := R.mp
  have hp : 0 < s := hs.symm ▸ div_pos h' (add_pos (add_pos one_pos h) h')
  have hk : s * (2 + z) < 1 := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [R.m1, mul_pos (sub_pos.mpr R.m1) (add_pos one_pos h)]
  have hf : s < 1 / 2 := by linarith only [hk, mul_pos hp h]
  have hb : s < 2 / 5 := by
    by_contra! hn
    linarith only [hk, hn, mul_le_mul_of_nonneg_left he hp.le,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hf.le)]
  obtain ⟨r, hr, ha⟩ := two (sub_nonneg.mpr he) (by linarith : z + s - 1 < 2 / 5)
  obtain ⟨w, hw, hw'⟩ := two hp.le hb
  have hd := sub_nonneg.mpr ((hs.trans_lt R.ds).le)
  exact enter E hr hd hw hp.le (.inr rfl) ha hw' rfl

end Region

end
end SPR.N8.Tables33
