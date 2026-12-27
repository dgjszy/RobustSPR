import SPR.N9.LowWindow.Map

/-!
# Keep both low estimates below the two slopes

The clipped second estimate may lose at most η − R. The clipping is
done before applying the square inequality, so no monotonicity of
a difference of two costs is presumed.
-/

noncomputable section
namespace SPR.N9.LowWindow

/-- High-root conditions used in the two independent directions. -/
structure High (v : Chart) : Prop where
  reach : v.H + v.a < v.I
  strong : v.H + v.P < v.I + (v.η - v.R)
  dual : ∀ a p : ℝ, 0 ≤ a → a ≤ v.a → 0 ≤ p → p ≤ v.P →
    v.H + (a + p - 2 * PeakReserve.cost (a * p) v.C / v.h) < v.I + (v.η - v.R)
  extent : v.y < 2
  prod : v.y * v.n < 1 - v.x

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)
open Chord9 Secant

theorem left_price : (chart M).a < Chord9.first M := by
  change r M / z M + s M / z M - c M / z M < _
  rw [← add_div,← sub_div]
  exact PeakReserve.first M

theorem right_price :
    (chart M).P + (chart M).R - (chart M).η < Chord9.second M := by
  change P M / z M + R M / z M - η M / z M < _
  rw [add_comm,← add_div,← sub_div]
  exact PeakReserve.second M

theorem joint_price (p : Peak M) : (chart M).H + joint p < (chart M).I := by
  have ht := domain M (Descent.fifthRow M)
  have hy : 0 < Secant.y M := pp M _
  have hu := (mul_lt_mul_of_pos_left p.gap (PeakReserve.tp M)).trans ht
  have hx := PeakReserve.high p.xp p.gap hu ht (PeakReserve.lt₁ M) (PeakReserve.lt₂ M)
    ((PeakPrice.joint_below p).1.trans (PeakReserve.lt₁ M)) (PeakPrice.joint_drop p)
  have hp := mul_pos (mul_pos (sub_pos.mpr (PeakReserve.lt₁ M))
    (sub_pos.mpr (PeakReserve.lt₂ M)))
    (add_pos (div_pos p.xp (sub_pos.mpr hu)) (div_pos hy (sub_pos.mpr ht)))
  change PeakPrice.top M - PeakPrice.left M + joint p < PeakPrice.right M
  linarith only [hx,hp]

theorem reaches : (chart M).H + (chart M).a < (chart M).I := by
  obtain ⟨q⟩ := exists_peak M
  exact (add_lt_add_right ((left_price M).trans (joint_left q)) _).trans (joint_price M q)

theorem strong : (chart M).H + (chart M).P < (chart M).I + ((chart M).η - (chart M).R) := by
  obtain ⟨q⟩ := exists_peak M
  linarith only [right_price M,joint_right q,joint_price M q]

theorem together {a b : ℝ} (ha : 0 < a) (hc : a ≤ (chart M).a)
    (hb : 0 < b) (hd : b ≤ (chart M).P + (chart M).R - (chart M).η) :
    (chart M).H + (a + b - 2 * PeakReserve.cost (a * b) (chart M).C / (chart M).h) <
      (chart M).I := by
  obtain ⟨q⟩ := exists_peak M
  have hm := (PeakPrice.joint_below q).1.trans (PeakReserve.lt₁ M)
  have ht := PeakReserve.sum q.xp q.gap (PeakReserve.tp M) (domain M _)
    (PeakReserve.lt₁ M) (PeakReserve.lt₂ M) hm ha hb
    (PeakReserve.low q.xp q.gap (left_good M) (right_good M) ha
      (hc.trans_lt (left_price M)) hb (hd.trans_lt (right_price M))) (PeakPrice.joint_drop q)
  change (chart M).h * ((chart M).h + a + b - (chart M).L - (chart M).I) <
    2 * PeakReserve.cost (a * b) (chart M).C at ht
  have he := (lt_div_iff₀ (chart M).hp).mpr (by rw [mul_comm] at ht; exact ht)
  unfold Chart.H
  linarith only [he]

end SPR.N9.LowWindow
end
