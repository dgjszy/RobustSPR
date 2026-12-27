import SPR.N9.GapRatio.Physical
import SPR.N9.ChordFree.Translate

/-!
# The full two-pole factor in the fourth band

Keep the first weak root in the head, so the remaining factor contains
only increasing positive ratios. Here the origin is the first lower odd root.
-/
namespace SPR.N9.GapCost
noncomputable section
open GapRatio

def gain (r s c e t : ℝ) := (t - r) * (t - s) / ((t - c) * (t - e))
def weight (α l j O N t : ℝ) := (t - α) / t * ((l - t) / (j - t)) * ((O - t) / (N - t))

variable {α l j O N u v r s c e t : ℝ}

theorem gain_pos (hr : r < s) (hc : c < s) (he : e < s) (ht : s < t) :
    0 < gain r s c e t :=
  div_pos (mul_pos (sub_pos.mpr (hr.trans ht)) (sub_pos.mpr ht))
    (mul_pos (sub_pos.mpr (hc.trans ht)) (sub_pos.mpr (he.trans ht)))

theorem reprice (Y h d : ℝ) :
    gain r s c e t * tail h Y d t * weight α l j O N t =
    core s c e h Y d t * extra r α l j O N t := by
  unfold gain weight core head extra
  simp only [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]

private theorem grow (huv : u < v) (hv : v < j) (hj : j < l) :
    (l - u) / (j - u) < (l - v) / (j - v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (huv.trans hv)) (sub_pos.mpr hv)]
  linarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hj)]

theorem rising (hp : 0 < α) (ha : α < u) (huv : u < v) (hvj : v < j) (hjl : j < l)
    (hvn : v < N) (hno : N < O) :
    0 < weight α l j O N u ∧ weight α l j O N u < weight α l j O N v := by
  have hu := hp.trans ha
  have ht := div_pos (sub_pos.mpr ha) hu
  have he := div_pos (sub_pos.mpr (huv.trans (hvj.trans hjl))) (sub_pos.mpr (huv.trans hvj))
  have hn := div_pos (sub_pos.mpr (huv.trans (hvn.trans hno))) (sub_pos.mpr (huv.trans hvn))
  have hb : (u - α) / u < (v - α) / v := by
    rw [div_lt_div_iff₀ hu (hu.trans huv)]
    linarith only [mul_pos hp (sub_pos.mpr huv)]
  have h₁ := mul_lt_mul hb (grow huv hvj hjl).le he (ht.trans hb).le
  exact ⟨mul_pos (mul_pos ht he) hn,
    mul_lt_mul h₁ (grow huv hvn hno).le hn ((mul_pos ht he).trans h₁).le⟩

end
end SPR.N9.GapCost

namespace SPR.N9.FreePin.Layout
noncomputable section
open GapRatio GapCost Terminal Terminal.Frame Polynomial
variable (C : Layout)

/-- Drop only the three increasing ratios, keeping the complete early gain. -/
theorem gain_falls :
    gain C.r C.s C.c C.ξ C.v * tail C.h C.Y C.d C.v <
      gain C.r C.s C.c C.ξ C.u * tail C.h C.Y C.d C.u := by
  have huv := C.ui.trans (C.iK.trans C.Kv)
  have hu := C.αz.trans (C.zr.trans (C.ra.trans
    (C.aρ.trans (C.ρc.trans (C.strictCS.trans C.su)))))
  have hj := C.vd.trans C.dj
  have hl := C.jp.trans (C.pN.trans (C.Nδ.trans (C.δq.trans C.ql)))
  have hn := hj.trans (C.jp.trans C.pN)
  obtain ⟨ha,hb⟩ := rising (C.origin.trans C.ωα) hu huv hj hl hn (C.Nδ.trans C.δO)
  refine eliminate C.ui C.iK C.Kv ha hb (div_pos (mul_pos C.lop (C.lead_pos false false))
    (mul_pos C.hp (C.lead_pos true false))) ?_ ?_
  · rw [reprice]
    apply C.read_lower C.su (huv.trans C.vd)
    rw [sheet, taylor_eval, u, sub_add_cancel]
    exact C.four.zero _ _ (by decide) (by decide)
  · rw [reprice]
    apply C.read_lower (C.su.trans huv) C.vd
    rw [sheet, taylor_eval, v, sub_add_cancel]
    exact C.fourH.zero _ _ (by decide) (by decide)

end
end SPR.N9.FreePin.Layout
