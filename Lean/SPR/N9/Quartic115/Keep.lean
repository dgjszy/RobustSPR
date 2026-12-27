import SPR.N9.Quartic115.Cut

/-!
# Retaining both late factors in the first-root price
-/
namespace SPR.N9.Quartic115
noncomputable section

open SPR.N8 SPR.N8.Bridge115
variable (D : Bridge115.Data)

theorem terminal {u : ℝ} (hu : D.m < u) (hz : D.F u = 0) : D.θ < u := by
  have he := D.excess.2 u hu.le
  rw [hz,Data.R,D.line] at he
  have hb := D.bx.trans (D.xm.trans hu)
  have hp : 0 < D.U u := mul_pos (mul_pos (sub_pos.mpr (D.ab.trans hb))
    (sub_pos.mpr hb)) (sub_pos.mpr hu)
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right he hp.le) D.up.le)

private theorem charge {u v t : ℝ} (ht : D.τ < t) (hv : u < v) :
    (u-t)*(v-D.τ) < (v-t)*(u-D.τ) := by
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hv)]

theorem stronger {v t : ℝ} (hv : D.m < v) (hf : D.F v = 0) (ht : D.τ < t)
    (hx : t < D.x) (hz : D.X t = 0) (he : D.E D.τ ≤ D.E t) :
    (D.a-D.τ)*(D.b-D.τ)*(v-D.τ)^2 < 2*((D.a-t)*(D.b-t))*(v-t)^2 := by
  have hp := he.trans_lt (Data.Reduction.price ht hx hz)
  rw [← D.at_start] at hp
  have hm := hx.trans D.xm
  have hθ := hx.trans D.xθ
  have hk := terminal D hv hf
  have h₁ := charge D ht hv
  have h₂ := charge D ht hk
  have hb := (D.distances ht hx hz he)
  have hg := mul_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.τb)
  have ha := hg.trans hb
  have h₃ := sub_pos.mpr (ht.trans (hm.trans hv))
  have h₄ := sub_pos.mpr (hm.trans hv)
  have h₅ := sub_pos.mpr D.τm
  have h₆ := sub_pos.mpr (ht.trans hθ)
  have h₇ := mul_lt_mul_of_pos_right h₁ (mul_pos (sub_pos.mpr hθ) h₃)
  have h₈ := mul_lt_mul_of_pos_left h₂ (mul_pos h₄ h₅)
  have h₉ := mul_lt_mul_of_pos_left (show
      (D.m-t)*(D.θ-t)*(v-D.τ)^2 < (D.m-D.τ)*(D.θ-D.τ)*(v-t)^2 by
        linarith only [h₇,h₈]) (mul_pos ha D.up)
  rw [Data.R,Data.R,D.line,D.line,Data.U,Data.U] at hp
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos h₅ h₆) D.up).le
  linarith only [h₉,mul_lt_mul_of_pos_right hp (sq_pos_of_pos h₃)]

end
end SPR.N9.Quartic115
