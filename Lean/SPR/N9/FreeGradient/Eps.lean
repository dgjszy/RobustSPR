import SPR.N9.FreeGradient.Drop

/-!
# The square root is used before rounding at both terminal readings
-/

noncomputable section
namespace SPR.N9.FreeGradient
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}

theorem capped_loss {rt pr : ℕ} {x s : ℝ} (h : Fits v t) (d : Fourth j t)
    (hs : val pr ≤ s) (hp : x ≤ 1)
    (hx : x < min t.plain (t.bendAt (Real.sqrt (val rt))) + t.dropAt s) :
    x ≤ val (eps v j rt pr) := by
  have hh := drop_guard h d hs
  have hu : 0 ≤ t.dropAt s :=
    div_nonneg (div_pos (mul_pos t.νp t.Qp) t.qp).le
      (add_nonneg zero_le_one (mul_nonneg ((nn _).trans hs) (sub_nonneg.mpr t.νo.le)))
  have he := bend_guard h d (sub_le_self x hu |>.trans hp)
    (sub_le_iff_le_add.mpr hx.le)
  exact upper_lo (hp.trans_eq unit.symm)
    ((sub_add_cancel x (t.dropAt s)).symm.trans_le (addU he hh))

theorem ratio_min (h : Fits v t) (r : First f t) :
    val (divD f.t v.S) ≤ t.P := ratio_lower r.t0 h.S t.sp

theorem ep_up (h : Fits v t) (r : First f t) (d : Fourth j t) :
    t.ep ≤ val (eps v j (divD f.t v.S) (divD f.e v.S)) := by
  refine capped_loss h d (ratio_lower r.e h.S t.sp) t.ep_le
    (t.ep_limit (Real.sqrt_nonneg _) ?_)
  rw [Real.sq_sqrt (nn _)]
  exact (le_div_iff₀ t.sp).mp (ratio_min h r)

theorem ey_up (h : Fits v t) (r : First f t) (d : Fourth j t) :
    t.ey ≤ val (eps v j f.t f.e) :=
  capped_loss h d r.e t.ey_le (t.ey_limit (Real.sqrt_nonneg _)
    ((Real.sq_sqrt (nn _)).trans_le r.t0))


end SPR.N9.FreeGradient
end
