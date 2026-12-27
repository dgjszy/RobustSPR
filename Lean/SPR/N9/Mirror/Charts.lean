import SPR.N9.Mirror.Transfer
import SPR.N9.Ratio.Peel

/-!
# Reflected-chord test in original coordinates

Only values and distances are inverted in the second implication. No
monicity, interval or normalization condition is transported to a new box.
-/

namespace SPR.N9.Mirror

open Polynomial Ratio

variable {P L : ℝ[X]} {u v p q x y w : ℝ}

theorem direct_change (hu : 0 < u) (hv : 0 < v) (pu : 0 < L.eval u) (pv : 0 < L.eval v) :
    changeLog (L.eval u / u) (L.eval v / v) = growth u v L - step u v 0 := by
  unfold step growth changeLog
  rw [Real.log_div pv.ne' hv.ne',Real.log_div pu.ne' hu.ne',sub_zero,sub_zero]
  ring

theorem inverse_change (hu : 0 < u) (hv : 0 < v) (pu : 0 < L.eval u) (pv : 0 < L.eval v) :
    changeLog ((v⁻¹) ^ 2 * L.eval (v⁻¹)⁻¹) ((u⁻¹) ^ 2 * L.eval (u⁻¹)⁻¹) =
      2 * step u v 0 - growth u v L := by
  unfold step growth changeLog
  rw [inv_inv,inv_inv,Real.log_mul (by positivity) pu.ne',Real.log_mul (by positivity) pv.ne',
    Real.log_pow,Real.log_pow,Real.log_inv,Real.log_inv,sub_zero,sub_zero]
  push_cast
  ring

theorem inverse_step (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hux : u ≠ x) (hvx : v ≠ x) :
    step v⁻¹ u⁻¹ x⁻¹ = step u v 0 - step u v x := by
  have h {a : ℝ} (ha : 0 < a) (hn : a ≠ x) :
      Real.log (a⁻¹ - x⁻¹) = Real.log (a - x) - Real.log a - Real.log x := by
    rw [show a⁻¹ - x⁻¹ = -(a - x) / (a * x) by field_simp; ring,
      Real.log_div (neg_ne_zero.mpr (sub_ne_zero.mpr hn)) (mul_pos ha hx).ne',
      Real.log_neg_eq_log,Real.log_mul ha.ne' hx.ne']
    ring
  unfold step changeLog
  rw [h hu hux,h hv hvx,sub_zero,sub_zero]
  ring

theorem forward (h : Peel P L x y w) (hu : 0 < u) (huv : u < v) (hvx : v < x)
    (hxp : x < p) (hpq : p < q)
    (pu : 0 < P.eval u) (pv : 0 < P.eval v) (pp : 0 < P.eval p) (pq : 0 < P.eval q)
    (he : step u v 0 + step u v x + 2 * step u v y + 2 * step u v w < growth u v P) :
    step p q 0 + step p q u + step p q v + step p q x + 2 * step p q y +
      2 * step p q w < growth p q P := by
  have hv := hu.trans huv
  have hp := (hv.trans hvx).trans hxp
  have hq := hp.trans hpq
  have hm := transport (direct h.sheet) hu huv hvx hxp hpq
    (div_pos (h.pos pu) hu) (div_pos (h.pos pv) hv)
    (div_pos (h.pos pp) hp) (div_pos (h.pos pq) hq)
  rw [direct_change hu hv (h.pos pu) (h.pos pv),direct_change hp hq (h.pos pp) (h.pos pq)] at hm
  have ht := hm (by linarith only [he,h.rate pu pv])
  linarith only [ht,h.rate pp pq]

theorem backward (h : Peel P L w x y) (hp : 0 < p) (hpq : p < q) (hqy : q < y)
    (hyu : y < u) (huv : u < v)
    (pu : 0 < P.eval u) (pv : 0 < P.eval v) (pp : 0 < P.eval p) (pq : 0 < P.eval q)
    (he : growth u v P < 3 * step u v 0 + 2 * step u v w + 2 * step u v x + step u v y) :
    growth p q P < step p q 0 + step p q u + step p q v + step p q y + 2 * step p q x +
      2 * step p q w := by
  have hq := hp.trans hpq
  have hy := hq.trans hqy
  have hu := hy.trans hyu
  have hv := hu.trans huv
  have pos {t : ℝ} (ht : 0 < t) (htp : 0 < P.eval t) :
      0 < (t⁻¹) ^ 2 * L.eval (t⁻¹)⁻¹ := by
    rw [inv_inv]
    exact mul_pos (by positivity) (h.pos htp)
  have hm := transport (reciprocal h.sheet) (inv_pos.mpr hv)
    (inv_lt_inv₀ hv hu |>.mpr huv) (inv_lt_inv₀ hu hy |>.mpr hyu)
    (inv_lt_inv₀ hy hq |>.mpr hqy) (inv_lt_inv₀ hq hp |>.mpr hpq)
    (pos hv pv) (pos hu pu) (pos hq pq) (pos hp pp)
  have hqu := hqy.trans hyu
  have hpu := hpq.trans hqu
  rw [inverse_change hu hv (h.pos pu) (h.pos pv),inverse_change hp hq (h.pos pp) (h.pos pq),
    inverse_step hu hv hy hyu.ne' (hyu.trans huv).ne',
    inverse_step hp hq hv (hpu.trans huv).ne (hqu.trans huv).ne,
    inverse_step hp hq hu hpu.ne hqu.ne,
    inverse_step hp hq hy (hpq.trans hqy).ne hqy.ne] at hm
  have ht := hm (by linarith only [he,h.rate pu pv])
  linarith only [ht,h.rate pp pq]

end SPR.N9.Mirror

