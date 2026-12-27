import SPR.N9.Twelve.Low

/-!
# Signs at the common lower contacts and at the true roots
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem at_even {t : ℝ} (he : D.high t = 0 ∨ D.S t = 0) :
    D.comparison t = D.p * (D.odd t * D.low t) := by
  have hz := mul_eq_zero.mpr he
  rw [S] at hz
  rw [comparison,h.upper]
  linear_combination hz

theorem at_odd {t : ℝ} (he : D.odd t = 0) :
    D.comparison t = D.weak t * (D.low t * D.high t) := by
  rw [comparison,h.upper,he]
  ring

theorem mark_π : D.comparison D.π < 0 := by
  rw [h.at_even (.inl (by simp [high]))]
  exact mul_neg_of_pos_of_neg D.pp (mul_neg_of_pos_of_neg D.odd_π D.low_π)

theorem mark_δ : D.comparison D.δ < 0 := by
  rw [h.at_even (.inl (by simp [high]))]
  exact mul_neg_of_pos_of_neg D.pp (mul_neg_of_pos_of_neg D.odd_δ D.low_δ)

theorem mark_τ : D.comparison D.τ < 0 := by
  rw [h.at_even (.inr h.first)]
  exact mul_neg_of_pos_of_neg D.pp (mul_neg_of_pos_of_neg D.odd_τ D.low_τ)

theorem mark_x : D.comparison D.x < 0 := by
  rw [h.at_even (.inr h.middle)]
  exact mul_neg_of_pos_of_neg D.pp (mul_neg_of_neg_of_pos D.odd_x D.low_x)

theorem mark_η : D.comparison D.η < 0 := by
  rw [h.at_odd (by simp [odd])]
  exact mul_neg_of_neg_of_pos D.weak_η (mul_pos_of_neg_of_neg D.low_η D.high_η)

theorem mark_d : 0 < D.comparison D.d := by
  rw [h.at_odd (by simp [odd])]
  exact mul_pos D.weak_d (mul_pos D.low_d D.high_d)

theorem mark_z : D.comparison D.z < 0 := by
  rcases h.choice with hz|hz
  · have hs := D.sd.trans (D.dx.trans (D.xβ.trans (D.βk.trans D.kz)))
    have hr := (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans
       (D.sd.trans (D.dx.trans (D.xβ.trans (D.βk.trans D.kz))))))))))
    have hl := D.zm.trans (D.mj.trans (D.jδ.trans D.δl))
    have hi := D.id'.trans (D.dx.trans (D.xβ.trans (D.βk.trans D.kz)))
    have hn := D.zm.trans (D.mj.trans (D.jδ.trans D.δn))
    have hx : 0 < D.weak D.z := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)) (sub_neg.mpr hz.1)) (sub_neg.mpr hl)
    have hf : D.low D.z < 0 := mul_neg_of_pos_of_neg (mul_pos
      (mul_pos (sub_pos.mpr (D.ατ.trans (D.τr.trans hr))) (sub_pos.mpr hi)) (sub_pos.mpr D.kz))
      (sub_neg.mpr hn)
    have he := hz.2
    rw [S] at he
    have hp := pos_of_mul_pos_right
      (show 0 < D.g*D.odd D.z by linarith only [he,mul_neg_of_pos_of_neg hx hf]) D.gp.le
    rw [h.at_even (.inr hz.2)]
    exact mul_neg_of_pos_of_neg D.pp (mul_neg_of_pos_of_neg hp hf)
  · rw [hz,h.at_odd (by simp [odd])]
    exact mul_neg_of_neg_of_pos D.weak_ν (mul_pos_of_neg_of_neg D.low_ν D.high_ν)

end Live

end
end SPR.N9.Twelve.Frame
