import SPR.N9.Ratio115.Floor

/-!
# The same two spacing ratios occur in the early and the late estimate
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 Ratio115 Chord12
variable (D : Frame)

def window := (D.η-D.τ)/(D.a-D.τ)*((D.π-D.τ)/(D.b-D.τ))
def latePenalty := (D.ρ-D.τ)/(D.a-D.τ)*((D.c-D.τ)/(D.b-D.τ))

theorem window_pos : 0 < D.window := mul_pos
  (div_pos (sub_pos.mpr D.τη) (sub_pos.mpr D.τa))
  (div_pos (sub_pos.mpr (D.τc.trans D.cπ)) (sub_pos.mpr D.τb))

theorem penalty_pos : 0 < D.latePenalty := mul_pos
  (div_pos (sub_pos.mpr (D.τa.trans D.aρ)) (sub_pos.mpr D.τa))
  (div_pos (sub_pos.mpr D.τc) (sub_pos.mpr D.τb))

theorem mass_pos : 0 < D.mass :=
  div_pos (mul_pos (sub_pos.mpr D.τr) (sub_pos.mpr D.τs))
    (mul_pos (sub_pos.mpr D.τc) (sub_pos.mpr D.τη))

theorem share_window : D.mass*D.window = D.zeroShare D.τ := by
  have hh := sub_pos.mpr D.τη
  unfold mass window zeroShare
  field_simp

theorem before_window : D.beforeD D.τ = D.window*D.latePenalty := by
  unfold beforeD ratio window latePenalty
  rw [← neg_sub D.a,← neg_sub D.ρ,← neg_sub D.η,← neg_sub D.c,← neg_sub D.b,← neg_sub D.π]
  simp only [neg_div_neg_eq]
  ring

theorem before_small : D.beforeD D.β ≤ 1 := by
  have ho (u v : ℝ) (hu : u < v) (hv : v < D.β) :
      ratio u v D.β ≤ 1 :=
    (div_le_one (sub_pos.mpr (hu.trans hv))).mpr (sub_le_sub_left hu.le _)
  have hm (u v : ℝ) (hu : u < v) (hv : v < D.β) :
      0 < ratio u v D.β :=
    div_pos (sub_pos.mpr hv) (sub_pos.mpr (hu.trans hv))
  have hb := D.bx.trans D.xβ
  have he := D.ηb.trans hb
  have hr := D.ρη.trans he
  have hp := D.πx.trans D.xβ
  have hc := D.cπ.trans hp
  have h := mul_le_one₀ (ho _ _ D.aρ hr) (hm _ _ (D.aρ.trans D.ρη) he).le
    (ho _ _ (D.aρ.trans D.ρη) he)
  have k := mul_le_one₀ h (hm _ _ D.bc hc).le (ho _ _ D.bc hc)
  exact mul_le_one₀ k (hm _ _ (D.bc.trans D.cπ) hp).le (ho _ _ (D.bc.trans D.cπ) hp)

end
end SPR.N9.Twelve.Frame
