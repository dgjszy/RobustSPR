import SPR.N9.GapCost.Physical

/-!
# The same last weak pole in the fourth and fifth readings

Only the outer two strictly increasing ratios are discarded. The equation
at each contact still uses the original gain.
-/
namespace SPR.N9.RetainPole
noncomputable section
open GapCost

def front (α O N t : ℝ) := (t - α) / t * ((O - t) / (N - t))
def pole (j l t : ℝ) := (l - t) / (j - t)

variable {α O N u v : ℝ}

theorem growing (hp : 0 < α) (ha : α < u) (huv : u < v) (hv : v < N) (ho : N < O) :
    0 < front α O N u ∧ front α O N u < front α O N v := by
  have hu := hp.trans ha
  have ht := div_pos (sub_pos.mpr ha) hu
  have hn := div_pos (sub_pos.mpr (huv.trans (hv.trans ho))) (sub_pos.mpr (huv.trans hv))
  have hb : (u - α) / u < (v - α) / v := by
    rw [div_lt_div_iff₀ hu (hu.trans huv)]
    linarith only [mul_pos hp (sub_pos.mpr huv)]
  have h₁ : (O - u) / (N - u) < (O - v) / (N - v) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (huv.trans hv)) (sub_pos.mpr hv)]
    linarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr ho)]
  exact ⟨mul_pos ht hn, mul_lt_mul hb h₁.le hn (ht.trans hb).le⟩

theorem charge (u j l : ℝ) : pole j l u * front α O N u = weight α l j O N u := by
  unfold pole front weight
  ring

end
end SPR.N9.RetainPole

namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial GapRatio GapCost RetainPole Terminal Terminal.Frame
variable (C : Layout)

/-- Keep the full weak last-root factor after cancelling the true first and last roots. -/
theorem fall_with_pole :
    C.pairGain * C.pairCost * pole C.j C.l C.v <
      gain C.r C.s C.c C.ξ C.u * tail C.h C.Y C.d C.u * pole C.j C.l C.u := by
  have huv := C.ui.trans (C.iK.trans C.Kv)
  have hu := C.αz.trans (C.zr.trans (C.early_order.1.trans (C.strictCS.trans C.su)))
  have hn := C.vd.trans (C.dj.trans (C.jp.trans C.pN))
  obtain ⟨ha, hb⟩ := growing (C.origin.trans C.ωα) hu huv hn (C.Nδ.trans C.δO)
  refine eliminate C.ui C.iK C.Kv ha hb (div_pos (mul_pos C.lop (C.lead_pos false false))
    (mul_pos C.hp (C.lead_pos true false))) ?_ ?_
  · rw [mul_assoc _ (pole _ _ _), RetainPole.charge, reprice]
    apply C.read_lower C.su (huv.trans C.vd)
    rw [sheet, taylor_eval, u, sub_add_cancel]
    exact C.four.zero _ _ (by decide) (by decide)
  · unfold pairGain pairCost
    rw [mul_assoc _ (pole _ _ _), RetainPole.charge, reprice]
    apply C.read_lower (C.su.trans huv) C.vd
    rw [sheet, taylor_eval, v, sub_add_cancel]
    exact C.fourH.zero _ _ (by decide) (by decide)

end
end SPR.N9.FreePin.Layout
