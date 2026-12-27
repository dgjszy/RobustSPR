import Mathlib.Tactic

/-!
# Moving the upper comparison back to the shorter chord

Two linear fractional expressions suffice, with all roots allowed
to coincide across the two odd lists.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace Return

def slope (a b e s : ℝ) := (1+e-a-b+(e-a*b)*s)/(1+e*s)
def gain (a b e c s : ℝ) := (1+c*s)/(1+s)*slope a b e s-c

def passes (a b e c u v s : ℝ) :=
  (1 - v * s) * (1 + c * s) * (1 + a * s) * (1 + b * s) < (1 - u * s) * (1 + e * s) * (1 + s)

variable {a b c e u v t h : ℝ}

theorem iff_gain (he : 0 < e) (ht : 0 < t) :
    passes a b e c u v t ↔ u - v < (1 - v * t) * gain a b e c t := by
  unfold passes gain slope
  have h₁ : 0 < 1+e*t := by positivity
  have h₂ : 0 < 1+t := by positivity
  field_simp
  constructor
  · intro he'
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [he']
  · intro he'
    linarith only [mul_lt_mul_of_pos_left he' ht]

theorem shorter (he : 0 < e) (hb : e < b) (ha : e < a) (hc : 0 < c) (hc' : c < 1)
    (hv : 0 < v) (hu : v ≤ u) (ht : 0 < t) (hh : t < h) (hp : 0 < 1 - v * h)
    (hr : passes a b e c u v h) : passes a b e c u v t := by
  have hh' := ht.trans hh
  rw [iff_gain he hh'] at hr
  rw [iff_gain he ht]
  have hd : 0 < gain a b e c h := pos_of_mul_pos_right
    ((sub_nonneg.mpr hu).trans_lt hr) hp.le
  have hs : slope a b e h ≤ slope a b e t := by
    rw [slope,slope,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr hh)]
  have hk : (1+c*h)/(1+h) ≤ (1+c*t)/(1+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (sub_pos.mpr hc') (sub_pos.mpr hh)]
  have ht' : 0 < slope a b e h := pos_of_mul_pos_right
    (hc.trans (sub_pos.mp hd)) (by positivity)
  refine hr.trans_le (mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left hh.le hv.le) 1)
    ?_ hd.le (hp.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hh.le hv.le) 1)))
  exact sub_le_sub (mul_le_mul hk hs ht'.le (by positivity)) le_rfl

end Return

end
end SPR.N8.Stack
