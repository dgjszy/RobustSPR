import SPR.N9.SingleRatio.Factor
import SPR.N9.SingleBill.Crossing

/-!
# Two estimates for the second factor of the fifth contact

One uses only the lower bound on u. The other retains the ratio
of the two gaps above 1.
-/

noncomputable section
namespace SPR.N9.SingleRatio
open Dyadic SingleScale SingleCalc SingleBill WindowProof
variable {t : Layout} {G T rat : ℕ}

def ratio (t : Layout) := (t.s - 1) / (t.u - 1)
def outerFactor (t : Layout) := (t.v - t.s) / (t.v - 1)

theorem inv_le (ht : t.T ≤ val T) : val (divD scale T) ≤ t.u := by
  have hp := one_pos.trans t.up
  have hx := ratio_lower unit.le ht t.Tp
  rw [Layout.T,one_div_one_div] at hx
  exact hx

theorem small (hg : t.s ≤ val G) (ht : t.T ≤ val T) :
    val (inc (G - scale) (divD scale T - scale)) ≤ outerFactor t := by
  have hp := sub_pos.mpr t.vp
  have hn := sub_pos.mpr t.sv
  apply inc_le (div_pos hn hp).le
  have hv : val (divD scale T - scale) ≤ t.v - 1 := by
    rw [sub,unit]
    exact max_le hp.le (sub_le_sub ((inv_le ht).trans t.uv.le) le_rfl)
  have he : 1 - outerFactor t = (t.s - 1) / (t.v - 1) := by
    unfold outerFactor
    field_simp
    ring
  unfold outerFactor at he
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hv (div_pos (sub_pos.mpr t.ws) hp).le
  rw [div_mul_cancel₀ _ hp.ne'] at hh
  exact hh.trans (diff_upper hg unit.le)

theorem by_ratio (hr : ratio t ≤ val rat) : val (scale - rat) ≤ outerFactor t := by
  have hp := sub_pos.mpr t.vp
  have hu := sub_pos.mpr t.up
  apply clip (div_pos (sub_pos.mpr t.sv) hp).le
  rw [unit]
  have hh := (div_le_div_of_nonneg_left (sub_pos.mpr t.ws).le hu
    (sub_le_sub t.uv.le (le_refl (1:ℝ)))).trans hr
  have he : (t.v - t.s) / (t.v - 1) = 1 - (t.s - 1) / (t.v - 1) := by
    field_simp
    ring
  rw [he]
  exact sub_le_sub_left hh _

end SPR.N9.SingleRatio
end
