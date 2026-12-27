import SPR.N8.Triple.Window

/-!
# Polynomial form of the lower bound when the quartic term is harmless
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

def cut (a J M T z d h : ℝ) :=
  (d * (1 + z) - z) * T + 2 * J + (1 + d) * (M - 2 * a) - 3 + d - (1 - d) * (65 / 64 + a - h)

def cert (a J M T z f h : ℝ) :=
  f * (1 + M) * cut a J M T z z h - z * ((1 + z) * T + M - 2 * a + 1 + 65 / 64 + a - h)

theorem compact {l a u : ℝ} (hl : l ≤ a) (hu : a < u) :
    ∃ x, 0 ≤ x ∧ a = (l + u * x) / (1 + x) := by
  let x := (a-l)/(u-a)
  have hp : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hu).le
  refine ⟨x,hp,?_⟩
  rw [eq_div_iff (by positivity : 1+x ≠ 0)]
  have hh : x*(u-a) = a-l := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
  linarith only [hh]

theorem small {a z : ℝ} (hz : z ≤ 1) (hd : 1 - z < a ^ 2) :
    ∃ y, 0 ≤ y ∧ z = 1 - a ^ 2 * y / (1 + y) := by
  obtain ⟨y,hy,h⟩ := compact (sub_nonneg.mpr hz) hd
  refine ⟨y,hy,?_⟩
  rw [zero_add] at h
  linarith only [h]

theorem invert {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ y, 0 ≤ y ∧ a = b / (1 + y) := by
  refine ⟨(b-a)/a,div_nonneg (sub_nonneg.mpr hb) ha.le,?_⟩
  have hp := div_nonneg (sub_nonneg.mpr hb) ha.le
  rw [eq_div_iff (by positivity)]
  field_simp
  ring

end
end SPR.N8.Triple
