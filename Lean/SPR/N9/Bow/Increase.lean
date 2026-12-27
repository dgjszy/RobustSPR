import SPR.N9.Bow.Quadratic

/-!
# A single line through two exact readings forces increase to the right
-/
namespace SPR.N9.Bow
noncomputable section

open Polynomial Set Filter
open scoped Topology
variable {a x y v : ℝ} {F G : ℝ → ℝ}

theorem rising {R : ℝ[X]} {q l : ℝ} {G : ℝ → ℝ} (hd : R.natDegree ≤ 2)
    (hr : 0 < R.coeff 2) (hn : ∀ t, 0 ≤ t → 0 ≤ R.eval t)
    (hp : 0 ≤ a) (ha : a < x) (hx : x ≤ y) (hy : y < v) (hv : v < l) (hq : l < q)
    (hs : (v-a)*F a*weighted R q l a < G a)
    (he : (v-x)*F x*weighted R q l x = G x)
    (ht : ∃ e, ∀ t, G t = G x + e*(t-x))
    (hf : ∃ L, ContinuousAt L y ∧ ∀ t, x < t → t < v →
      (v-t)*F t*weighted R q l t - G t = (t-x)*(t-y)*L t)
    (h : Fall v x F) :
    0 < sec R q l a x := by
  have hxl := hx.trans_lt (hy.trans hv)
  have hal := ha.trans hxl
  have hl := hn l (hp.trans hal.le)
  have hz := falls_out ha hx hy hs he ht hf h (by
    intro t ht htv
    have k := htv.trans hv
    exact div_nonneg (mul_nonneg (sub_pos.mpr (k.trans hq)).le
      (hn t (hp.trans ht))) (sub_pos.mpr k).le) (by
    intro t ht hv'
    have k := hv'.trans hv
    rw [chord hd hal hxl,mul_div_cancel_left₀ _ (sub_pos.mpr ha).ne']
    linarith only [chord (q := q) hd hxl k,
      mul_lt_mul_of_pos_left (chord_lt hr hl hq ht.le ha k) (sub_pos.mpr ht)])
  have hh := sub_pos.mpr hz
  rw [chord hd hal hxl] at hh
  exact pos_of_mul_pos_right hh (sub_pos.mpr ha).le

end
end SPR.N9.Bow
