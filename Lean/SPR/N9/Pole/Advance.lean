import SPR.N9.Pole.Mass
import SPR.N9.Tilt.Barrier

/-!
# A single signed residue suffices for growth from c to d
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {p : ℝ[X]} {a b c d u v w y j e n r K : ℝ}

namespace Expansion

variable (H : Expansion p a y e n r)
include H

theorem margin (ha : 0 < a) (hc : a < c) (hu : c < u) (hv : u < v) (hd : v < d)
    (hw : d < w) (hy : w < y) (hj : y < j) (hp : 0 < p.eval y) (h₀ : 0 < p.eval 0)
    (h₁ : 0 < p.eval a) (hq : 0 ≤ p.coeff 5) (hk : 0 < K)
    (hK : p.coeff 4 + 2 * (c + y) * p.coeff 5 ≤ K)
    (ht : 1 / a + (1 / (u - a) - 1 / (j - a)) < p.derivative.eval a / p.eval a)
    (he : p.derivative.eval y / p.eval y <
      1 / y + (1 / (y - c) + 1 / (y - d)) + 4 / y - 2 / (y - u) - 2 / (y - v))
    (hm : K * ((d - c) * (w - c) * (j - c) ^ 2) < p.eval c)
    (hb : r < 0 → 3 * c + (y - c) < j - c) :
    0 < n + r * (y - c) := by
  have hu' := hv.trans (hd.trans (hw.trans hy))
  have hc' := ha.trans hc
  have hy' := hu.trans hu'
  have hd' := sub_pos.mpr (hu.trans (hv.trans hd))
  by_contra! hz
  have hr := H.final_rate ha hc hy' hp hz
  apply Tilt.barrier hc' (sub_pos.mpr hy') hd' (sub_lt_sub_right hw c)
    (hb (H.residue_neg hy' hp hc' hz))
  · apply Tilt.terminal hc' hd' (sub_lt_sub_right (hw.trans hy) c)
      (sub_pos.mpr hu) (sub_lt_sub_right hv c) (sub_lt_sub_right hd c)
      (sub_pos.mpr hc) (sub_lt_self _ ha)
    simp only [sub_add_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right]
    linarith only [hr,he]
  exact (mul_lt_mul_iff_right₀ hk).mp
    (hm.trans (H.mass ha hc hu hu' hp h₀ h₁ hq hK (start ha (hc.trans hu) hu' hj h₁ ht) hz))

omit H in
private theorem compare {x z : ℝ} (hx : 0 < x) (hz : x < z)
    (hn : 0 ≤ n) (he : 0 < n + r * z) : 0 < n/z + r ∧ n/z + r ≤ n/x + r := by
  refine ⟨?_,add_le_add_left (div_le_div_of_nonneg_left hn hx hz.le) _⟩
  apply (mul_pos_iff_of_pos_right (hx.trans hz)).mp
  rw [add_mul,div_mul_cancel₀ _ (hx.trans hz).ne']
  exact he

theorem increase (ha : 0 < a) (hc : a < c) (hd : c < d) (hy : d < y)
    (hp : 0 < p.eval y) (h₀ : 0 < p.eval 0) (hq : 0 ≤ p.coeff 5)
    (hs : 0 < slope p y a) (hz : 0 < n + r * (y - c)) : value p y c < value p y d := by
  have h₁ := ha.trans hc
  have h₂ := h₁.trans hd
  have h₃ := hc.trans hd
  have h₄ := hd.trans hy
  have h₅ := sub_pos.mpr hc
  have h₆ := sub_pos.mpr h₃
  have h₇ := sub_pos.mpr h₄
  have h₈ := sub_pos.mpr hy
  have he := H.ep h₀
  obtain ⟨hn,hl⟩ := compare h₈ (sub_lt_sub_left hd y) (H.nn hp.le ha (hc.trans h₄)) hz
  have hi : (c-a)/c < (d-a)/d := by
    rw [div_lt_div_iff₀ h₁ h₂]
    linarith only [mul_pos ha (sub_pos.mpr hd)]
  have hr (x : ℝ) (hx : 0 < x) (hy : x < y) :
      value p y x = value p y a + slope p y a*(x-a) + p.coeff 5*(x-a)^2 +
      e*(x-a)*((x-a)/x) + (x-a)^2*((n/(y-x)+r)/(y-x)) := by
    rw [H.inside hx hy,sq (y-x),← div_div]
    ring
  rw [hr c h₁ h₄,hr d h₂ hy]
  have := hn.trans_le hl
  have ht := div_pos h₅ h₁
  have := ht.trans hi
  refine add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ?_ ?_) ?_) ?_
  · gcongr
  · gcongr
  · gcongr
  apply mul_le_mul (pow_le_pow_left₀ h₅.le (sub_le_sub_right hd.le _) 2)
  · exact div_le_div₀ (hn.trans_le hl).le hl h₈ (sub_le_sub_left hd.le _)
  · exact (div_pos hn h₇).le
  exact sq_nonneg _

end Expansion

end
end SPR.N9.Pole

