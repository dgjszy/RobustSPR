import SPR.N9.FifthGain.PeakActual

/-!
# Two low chords taken at the maximizing point

Both endpoints are available. At the nearer endpoint the extrapolated
values are still positive because they dominate the true low readings.
-/

noncomputable section
namespace SPR.N9.PeakChord
open Secant Chord9

variable {x y A B U V : ℝ}

theorem extrapolate (hx : 0 < x) (h : x < y) (hc : 1 < cut x y A U) :
    U < 1 - rate x A * y := by
  rw [cut,lt_div_iff₀ (sub_pos.mpr h)] at hc
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [hc,congrArg (fun t : ℝ => t * y) (rate_eq hx A)]

theorem at_peak (hx : 0 < x) (h : x < y) (hu : 0 < U) (hv : 0 < V)
    (hc : 1 < cut x y A U) (hd : 1 < cut x y B V) :
    1 - rate x A * rate x B * x * y < cut x y (A * B) (U * V) := by
  have hp := extrapolate hx h hc
  have hq := extrapolate hx h hd
  have ht := mul_lt_mul hp hq.le hv (hu.trans hp).le
  rw [cut,lt_div_iff₀ (sub_pos.mpr h)]
  have he : y * (A * B) = y * ((1 - rate x A * x) * (1 - rate x B * x)) := by
    rw [rate_eq hx,rate_eq hx]
  linarith only [he,mul_lt_mul_of_pos_left ht hx]

theorem strict {X Y μ : ℝ} (hx : 0 < x) (h : x < y)
    (hm : 0 < μ) (hh : cut x y X Y < 1) (he : A = μ * X) (hc : μ * Y < B) :
    cut x y A B < μ := by
  rw [cut,div_lt_iff₀ (sub_pos.mpr h)] at hh ⊢
  rw [he]
  linarith only [mul_lt_mul_of_pos_left hc hx,mul_lt_mul_of_pos_left hh hm]

end SPR.N9.PeakChord
end
