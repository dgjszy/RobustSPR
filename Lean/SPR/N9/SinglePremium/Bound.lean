import SPR.N9.SinglePremium.Eliminate
import SPR.N9.SingleScale.Domain

/-!
# The sharpened estimate in both actual charts
-/
noncomputable section
namespace SPR.N9.SinglePremium
open SingleScale OuterOdds
variable (C : Pole44.Chart)

theorem strict {u v : ℝ} (hu : C.x < u) (hv : u < v) : gap C u < gap C v := by
  have hp := C.τc.trans (C.cd.trans C.dx)
  rw [gap,gap,div_lt_div_iff₀ (sub_pos.mpr (hp.trans hu))
    (sub_pos.mpr (hp.trans (hu.trans hv)))]
  linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hv)]

theorem floor_pos {r : ℝ} (hr : 0 < r) : 0 < floor r := by
  unfold floor
  positivity

theorem mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    floor p ≤ floor q := by
  have ht := hp.trans hpq
  rw [floor,floor,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_of_le_one_right ht (hpq.trans hq)
  linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr (hh.trans hq))]

theorem improved :
    let t := readout C
    floor (Real.sqrt t.head) < t.φ * (gap C C.l / t.J) := by
  have hh := gap_pos C C.xh
  have hj := late_strict C C.hj
  have hn := late_strict C C.hν
  have hl := strict C (C.xh.trans C.hj) C.jl
  have hu := strict C (C.xh.trans C.hν) C.νl
  have hp := (C.head_price le_rfl).1
  dsimp only
  rw [head_eq,Layout.φ,H_eq,M_eq,J_eq]
  apply eliminate hh hj hn hl hu (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hp.le]
  exact paid C

end SPR.N9.SinglePremium
end
