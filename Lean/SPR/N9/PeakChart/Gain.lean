import SPR.N9.PeakChart.Margins

/-!
# A single origin price controls the moving even price

The direction of the shift uses the reversed even scale. The original
scale gives the lower bound in terms of the first two roots. This version
applies to every nonnegative position below the second lower even root.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face) {t : ℝ}

def due (t : ℝ) := 1 + (z M - P M - R M) / (K M - t)

theorem due_pos (h : t < z M) : 1 < due M t := by
  have hh : 0 < z M - P M - R M := by linarith only [total M]
  exact lt_add_of_pos_right _ (div_pos hh (sub_pos.mpr (h.trans (E M).ik)))

theorem gain_identity (h : t < z M) :
    (E M).scale.flip.price (t / K M) = V M t := by
  have hk : 0 < K M := (E M).kp
  have hn : 0 < N M := (E M).np
  have hg : 0 < γ M := (E M).gp
  have hd : 0 < δ M := (E M).dp
  have hκ := (E M).κp
  have h₁ := sub_pos.mpr (h.trans (E M).ik)
  have h₂ := sub_pos.mpr ((h.trans (E M).ik).trans (kn M))
  have eq (v : ℝ) (hv : 0 < v) :
      1 - K M / v * (t / K M) = (v - t) / v := by field_simp
  unfold Scale.price
  rw [show (E M).scale.flip.p = V M 0 from (FifthGain.zero M).symm]
  change V M 0 * (1 - K M / δ M * (t / K M)) * (1 - K M / γ M * (t / K M)) /
    ((1 - K M / N M * (t / K M)) * (1 - t / K M)) = V M t
  rw [eq _ hd,eq _ hg,eq _ hn,
    show 1 - t / K M = (K M - t) / K M by rw [sub_div,div_self hk.ne']]
  simp only [V,sub_zero]
  field_simp

theorem origin : z M - P M - R M < (V M 0 - 1) * K M := by
  have hh := (E M).valid.first.2
  change z M / K M * (1 + (E M).α / z M - R M / z M - P M / z M) < (E M).p - 1 at hh
  rw [show (E M).α = 0 from M.z0,zero_div,add_zero] at hh
  have hz := RiseData.zp M
  have hk : 0 < K M := (E M).kp
  field_simp at hh
  rw [FifthGain.zero]
  linarith only [hh]

theorem due_lt (ht : 0 ≤ t) (h : t < z M) : due M t < V M t := by
  have hk : 0 < K M := (E M).kp
  have hi := h.trans (E M).ik
  have hp := sub_pos.mpr hi
  have he := (E M).valid.reflect.shift (div_nonneg ht hk.le) ((div_lt_one hk).mpr hi)
  rw [gain_identity M h,show (E M).scale.flip.p = V M 0 from (FifthGain.zero M).symm] at he
  apply lt_of_lt_of_le _ he
  rw [due,show 1 - t / K M = (K M - t) / K M by rw [sub_div,div_self hk.ne']]
  field_simp
  linarith only [origin M]

end SPR.N9.PeakChart
end
