import SPR.N9.FreeGradient.Amplitude

/-!
# Exact cancellation of the two positive parts of the signed secant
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

theorem factor_min (h : Fits v t) (r : First f t) (d : Fourth j t) :
    val (scale - mulU (eps v j (divD f.t v.S) (divD f.e v.S)) (scale - divD f.t v.S)) ≤
      t.factor := by
  exact sub_clamp t.factor_pos.le unit.le (prod_upper (ep_up h r d)
    (diff_upper unit.ge (ratio_min h r)) (sub_nonneg.mpr t.Po.le)) le_rfl

theorem signed (x y : ℕ) : val (x - y) - val (y - x) = val x - val y := by
  rw [Dyadic.sub,Dyadic.sub]
  rcases le_total (val x) (val y) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    ring

structure Sixth (z : Slope) (t : FreeUnit.Chart) : Prop where
  adj : t.adjusted ≤ val z.plus - val z.minus
  gs : val z.gs ≤ t.g
  paid : val z.paid ≤ t.paid

theorem sixth (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (w : Fifth y t) : Sixth (slope v f p a j y) t := by
  have hg := gain_low h.rl.le
  have hn := prod_lower (factor_min h r d)
    (addL (prod_lower (angle_floor h r b) u.s) hg)
  have ha := t.adjusted_bound.le.trans (sub_le_sub (ep_up h r d) hn)
  refine ⟨?_,seventh_g h r u b d w,prod_lower (addL unit.le hg) w.bp⟩
  dsimp only [FreeCalc.slope]
  rw [signed]
  exact ha


end SPR.N9.FreeGradient
end
