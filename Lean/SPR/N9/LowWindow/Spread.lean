import SPR.N9.LowWindow.High

/-!
# Uniform high-root bounds before enclosing any coordinate
-/

noncomputable section
namespace SPR.N9.LowWindow
open PeakReserve (cost)

theorem clipped (v : Chart) (ha₀ : v.H + v.a < v.I)
    (hp₀ : v.H + v.P < v.I + (v.η - v.R))
    (ht : ∀ {a b : ℝ}, 0 < a → a ≤ v.a → 0 < b → b ≤ v.P + v.R - v.η →
      v.H + (a + b - 2 * cost (a * b) v.C / v.h) < v.I)
    (a p : ℝ) (ha : 0 ≤ a) (hc : a ≤ v.a) (hp : 0 ≤ p) (hd : p ≤ v.P) :
    v.H + (a + p - 2 * cost (a * p) v.C / v.h) < v.I + (v.η - v.R) := by
  have hz := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (PeakReserve.nonneg (a * p) v.C)) v.hp.le
  rcases eq_or_lt_of_le ha with rfl|ha
  · linarith only [hp₀,hd,hz]
  rcases eq_or_lt_of_le hp with rfl|hp
  · linarith only [ha₀,hc,hz,v.Rη]
  let b := min p (v.P + v.R - v.η)
  have hb : 0 < b := lt_min hp (by linarith only [v.Rp,v.ηe,v.eP])
  have hh := ht ha hc hb (min_le_right _ _)
  have hv : p ≤ b + (v.η - v.R) := by
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith only [v.Rη]) (by linarith only [hd])
  have hm := PeakReserve.mono (mul_le_mul_of_nonneg_left (min_le_left p (v.P + v.R - v.η))
    ha.le) (le_refl v.C)
  have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 2)) v.hp.le
  unfold b at *
  linarith only [hh,hv,hl]

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem extent : (chart M).y < 2 := by
  rw [Chart.y,div_lt_iff₀ (chart M).Lp]
  change h M / z M - l M / z M < 2 * (l M / z M)
  rw [← sub_div,← mul_div_assoc,div_lt_div_iff_of_pos_right (RiseData.zp M)]
  exact SecantCap.twice M

theorem physical_cap : highResidue M < l M * (l M - z M) := by
  have ht : highResidue M < (l M - a M) * (l M - f M) :=
    lt_of_not_ge (RiseData.no_lift M)
  exact ht.trans_le (mul_le_mul (sub_le_self _ M.init)
    (sub_le_sub_left ((ig M).trans (gf M)).le _) (sub_pos.mpr (fl M)).le
    ((RiseData.zp M).trans (zl M)).le)

theorem product : (chart M).y * (chart M).n < 1 - (chart M).x := by
  have hz := RiseData.zp M
  have hl := hz.trans (zl M)
  change (h M / z M - l M / z M) / (l M / z M) *
    ((K M / z M - l M / z M) / (l M / z M)) < 1 - 1 / (l M / z M)
  rw [← sub_div,← sub_div,div_div_div_cancel_right₀ hz.ne',div_div_div_cancel_right₀ hz.ne']
  field_simp
  have ht := physical_cap M
  unfold highResidue at ht
  linarith only [ht]

/-- The spread bound works for every further decrease of either low input. -/
theorem high : High (chart M) where
  reach := reaches M
  strong := strong M
  dual := clipped (chart M) (reaches M) (strong M) (together M)
  extent := extent M
  prod := product M

end SPR.N9.LowWindow
end
