import SPR.N9.PeakPlace.Rows
import SPR.N9.PeakPlace.Mass

/-!
# The two normalized derivatives use the original four spectra
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

open Filter Topology

theorem stationary :
    P.model.rate + P.model.l*(1-∑ i, P.O i) + ∑ i, P.R i*P.model.pace i =
      ∑ i, P.O i*P.model.oddRate i ∧
    P.model.curve+∑ i, P.O i*P.model.oddFee i ≤ ∑ i, P.R i*P.model.evenFee i := by
  have h := (P.main_info.sub (Relative.sum P.even_info)).sub (Relative.sum P.odd_info)
  have hg : ∀ᶠ z in 𝓝 P.t, 0 < P.ref z := by
    filter_upwards [Ioo_mem_nhds P.jt P.tl] with z hz
    exact P.ref_pos hz.1 hz.2
  have hb := subtract_ref h P.reference (P.ref_pos P.jt P.tl) hg P.peak
  simp only [mul_sub,neg_mul,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.sum_mul,mul_left_comm (P.even _ P.t) 2,mul_left_comm (P.odd _ P.t) 2,
    ← Finset.mul_sum] at hb
  constructor
  · simp only [O,R,div_mul_eq_mul_div,← Finset.sum_div]
    field_simp [P.sp.ne']
    linarith only [hb.1]
  · simp only [O,R,div_mul_eq_mul_div,← Finset.sum_div]
    rw [le_div_iff₀ P.sp,add_mul,div_mul_cancel₀ _ P.sp.ne']
    linarith only [hb.2]

end Place
end
end SPR.N9.PeakPlace
