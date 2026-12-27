import SPR.N9.Recover115.Link

/-!
# Use true leading prices at both points and a common lower charge
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem gate {p q : ℝ} (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    D.denomCost p D.τ * D.kernelRatio D.τ * (q-D.x) <
    D.denomCost p D.x * D.kernelRatio D.x * (q-D.τ) := by
  have hm := D.xz.trans D.zm
  have ht := D.xj'.trans (hj.trans hq)
  rw [h.value h.first D.low_τ.ne D.τa.ne D.τb.ne (D.τx.trans hm) D.high_start.ne',
    h.value h.middle D.low_x.ne' D.ax.ne' D.bx.ne' hm D.high_mid.ne',
    D.split_term,D.split_term,div_lt_div_iff₀
      (sub_pos.mpr (D.τx.trans ht)) (sub_pos.mpr ht)] at hs
  exact hs
end Live

theorem kernel_start :
    D.kernelRatio D.τ = (D.d-D.τ)/(D.i-D.τ)*((D.β-D.τ)/(D.k-D.τ)) := by
  unfold kernelRatio Chord12.ratio
  rw [← neg_sub D.i,← neg_sub D.d,← neg_sub D.β,← neg_sub D.k,
    neg_div_neg_eq,neg_div_neg_eq]

theorem kernel_end :
    D.kernelRatio D.x = (D.x-D.d)/(D.x-D.i)*((D.β-D.x)/(D.k-D.x)) := by
  unfold kernelRatio Chord12.ratio
  rw [← neg_sub D.β,← neg_sub D.k,neg_div_neg_eq]

theorem kernel_pos : 0 < D.kernelRatio D.x := by
  rw [D.kernel_end]
  exact mul_pos (div_pos (sub_pos.mpr D.dx) (sub_pos.mpr (D.id'.trans D.dx)))
    (div_pos (sub_pos.mpr D.xβ) (sub_pos.mpr (D.xβ.trans D.βk)))

end
end SPR.N9.Twelve.Frame
