import SPR.N9.Tilt.Quadratic
import SPR.N9.Tilt.Barrier

/-!
# A negative initial quadratic price forces two strict rate bounds
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



namespace Split
variable {p : ℝ[X]} (S : Split p) {a u y j c d : ℝ}

theorem bad_rates (ha : 0 < a) (hu : a < u) (hy : u < y) (hj : y < j)
    (hp : 0 < p.eval a) (hf : phi S.B y a < 0)
    (hh : 1 / a + (1 / (u - a) - 1 / (j - a)) < p.derivative.eval a / p.eval a) :
    S.g a < (u - a) * S.rate a ∧ S.g a < (y - a) / 2 * S.rate a := by
  obtain ⟨hg,hb⟩ := S.above ha hp
  have hx := sub_pos.mpr (hu.trans hy)
  have he : 2*(a-S.B.m)/S.B.val a < -(2/(y-a)) := by
    rw [← neg_div,div_lt_div_iff₀ hb hx]
    unfold phi at hf
    linarith only [hf]
  have hm := div_lt_div_of_pos_left (zero_lt_one' ℝ) hx (sub_lt_sub_right hj a)
  have hn := div_lt_div_of_pos_left (zero_lt_one' ℝ) (sub_pos.mpr hu)
    (sub_lt_sub_right hy a)
  rw [S.normalized ha hp] at hh
  have h₁ : 1/(u-a) < S.rate a / S.g a ∧ 2/(y-a) < S.rate a / S.g a := by
    simp only [div_eq_mul_inv] at hm hn hh he ⊢
    constructor <;> linarith only [hh,hm,hn,he,inv_pos.mpr hx]
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) hg,div_lt_div_iff₀ hx hg] at h₁
  constructor <;> linarith only [h₁.1,h₁.2]

theorem bad_end (ha : 0 < a) (hy : a < y) (hp : 0 < p.eval y)
    (hf : phi S.B y a < 0) (hr : S.g a < (y - a) / 2 * S.rate a) :
    1 / y + 8 / (3 * (y - a)) < p.derivative.eval y / p.eval y := by
  obtain ⟨hg,hb⟩ := S.above (ha.trans hy) hp
  have h₁ := sub_pos.mpr hy
  have h₂ : 2 / (y-a) < 2*(y-S.B.m)/S.B.val y := by
    rw [switch] at hf
    rw [div_lt_div_iff₀ h₁ hb]
    linarith only [hf]
  have h₃ : 2 / (3*(y-a)) < S.rate y / S.g y := by
    rw [div_lt_div_iff₀ (by positivity) hg]
    linarith only [S.propagate ha hy (half_pos h₁) hr]
  rw [S.normalized (ha.trans hy) hp]
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  norm_num at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem bad_growth (ha : 0 < a) (hc : a < c) (hu : a < u)
    (hr : S.g a < (u - a) * S.rate a) :
    S.g c < (2 * (c - a) + (u - c)) * S.rate c := by
  convert S.propagate ha hc (sub_pos.mpr hu) hr using 2
  ring

end Split

end
end SPR.N9.Tilt

