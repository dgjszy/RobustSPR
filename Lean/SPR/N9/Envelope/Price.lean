import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A squared gap and the tangent correction

The two early double zeros supply the entire scalar margin. The true
right poles may be moved apart without decreasing that margin.
-/

namespace SPR.N9.Envelope

variable {D Z T G B m h r s w : ℝ}

private theorem square (hd : 0 < D) (hd' : D < 1) (hz : 0 < Z) (hz' : Z < 1)
    (hm : m = (1 - D) * (1 - Z)) (hh : h = D + Z + D * Z) :
    (1-m)*(1-m+h) < 4*(1-m-m*h) := by
  have ht := mul_pos (mul_pos hd hz)
    (add_pos (mul_pos hd (sub_pos.mpr hz')) (mul_pos hz (sub_pos.mpr hd')))
  rw [hh,hm]
  linarith only [ht,sq_nonneg (D-Z)]

private theorem surplus (hd : 0 < D) (hd' : D < 1) (hz : 0 < Z) (hz' : Z < 1)
    (hm : m = (1 - D) * (1 - Z)) (hb : m < B) (hb' : B < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ≤ s + (D + Z + D * Z) + r) :
    (1-B)*(1-B+w) < 4*((1+s)*(1+r)-m*(1+w)) := by
  let h := D+Z+D*Z
  have hh : 0 < h := by unfold h; positivity
  have hp : 0 < m := hm.symm ▸ mul_pos (sub_pos.mpr hd') (sub_pos.mpr hz')
  have ha := sub_pos.mpr hb'
  have hx := sub_pos.mpr (hb.trans hb')
  have h₁ := mul_nonneg (sub_nonneg.mpr hb.le) (add_nonneg (add_pos hx ha).le hh.le)
  have h₂ := mul_nonneg (add_nonneg hs hr) (show 0 ≤ 4*(1-m)-(1-B) by linarith)
  have h₃ := mul_nonneg (show 0 ≤ 1-B+4*m by linarith)
    (sub_nonneg.mpr (show w ≤ s + h + r from hw))
  linarith only [h₁,h₂,h₃,mul_nonneg hs hr,square hd hd' hz hz' hm (h := h) rfl]

/-- Convert the strict contact ratio into a nonnegative increment
which dominates the correction in its derivative. -/
theorem adjustment (hm : 0 < m) (ht : T < 1) (hgt : G < T)
    (hb : B < 1) (hmt : m ≤ 1 - T) (hprice : m * (1 - G) < B * (1 - T)) :
    m < B ∧ ∃ r : ℝ, 0 ≤ r ∧ B*(1-T) = m*(1-G)*(1+r) ∧ B-m-(T-G) ≤ r := by
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (hgt.trans ht)
  have hb' : m < B := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_left hgt 1) hm).trans hprice
  have he : m * (1-G) < 1-T :=
    hprice.trans (mul_lt_of_lt_one_left hp hb)
  let r := (B*(1-T)-m*(1-G))/(m*(1-G))
  have hr : 0 < r := div_pos (sub_pos.mpr hprice) (mul_pos hm hq)
  have eq : r * (m*(1-G)) = B*(1-T)-m*(1-G) :=
    div_mul_cancel₀ _ (mul_pos hm hq).ne'
  refine ⟨hb',r,hr.le,by linarith only [eq],?_⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [eq,mul_pos hr (sub_pos.mpr he),
    mul_nonneg (sub_pos.mpr hgt).le (sub_nonneg.mpr hmt)]

theorem price (hd : 0 < D) (hd' : D < 1) (hz : 0 < Z) (hz' : Z < 1)
    (hm : m = (1 - D) * (1 - Z)) (hb : m < B) (hb' : B < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : T < Z) (hg : 0 < G)
    (hadj : B - m - (T - G) ≤ r)
    (hw : w = s + 2 * D + 2 * Z + G - (1 - B) - T) :
    0 < w ∧ (1-B)*(1-B+w) < 4*((1+s)*(1+r)-m*(1+w)) := by
  constructor
  · linarith only [hd,ht,hs,hg,hm,hb,hw,mul_pos hd hz]
  apply surplus hd hd' hz hz' hm hb hb' hr hs
  linarith only [hadj,hw,hm]

end SPR.N9.Envelope

