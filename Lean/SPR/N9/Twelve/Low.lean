import SPR.N9.Twelve.Odd

/-!
# Five positive readings and the two extreme gaps
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

theorem low_zero {t : ℝ} (he : D.low t = 0 ∨ D.P t = 0) (hs : 0 < D.odd t * D.high t) :
    0 < D.comparison t := by
  have hh : D.low t * D.P t = 0 := mul_eq_zero.mpr he
  rw [comparison,hh,zero_add,mul_assoc]
  exact mul_pos D.gp hs

theorem mark_α : 0 < D.comparison D.α :=
  D.low_zero (.inl (by simp [low])) (mul_pos D.odd_α D.high_α)

theorem mark_k : 0 < D.comparison D.k :=
  D.low_zero (.inl (by simp [low])) (mul_pos D.odd_k D.high_k)

theorem mark_n : 0 < D.comparison D.n :=
  D.low_zero (.inl (by simp [low])) (mul_pos D.odd_n D.high_n)

theorem mark_a : 0 < D.comparison D.a :=
  D.low_zero (.inr (by simp [P])) (mul_pos D.odd_a D.high_a)

theorem mark_b : 0 < D.comparison D.b :=
  D.low_zero (.inr (by simp [P])) (mul_pos_of_neg_of_neg D.odd_b D.high_b)

variable {D} (h : D.Live)
include h

theorem Live.mark_m : 0 < D.comparison D.m := by
  have hw : D.weak D.m < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
       (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hm)))))))))))
      (sub_pos.mpr (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hm)))))) (sub_pos.mpr D.hm))
      (sub_neg.mpr (D.mj.trans (D.jδ.trans D.δl)))
  have ho : D.odd D.m ≠ 0 := by
    have hm : D.m ≠ D.ν := by
      intro he
      have h₀ : D.P D.m = 0 := by simp [P]
      rw [h.upper,he,show D.odd D.ν = 0 by simp [odd],mul_zero,add_zero] at h₀
      exact (mul_pos_of_neg_of_neg D.weak_ν D.high_ν).ne' h₀
    have hc := D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hm))))
    have hd := D.dx.trans (D.xβ.trans (D.βh.trans D.hm))
    have hp := (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans
       (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans
       D.hm)))))))))))))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hp.ne' (sub_pos.mpr hc).ne') (sub_pos.mpr hd).ne')
      (sub_neg.mpr D.mj).ne) (sub_pos.mpr ((D.ηb.trans D.bc).trans hc)).ne')
      (sub_pos.mpr (D.βh.trans D.hm)).ne') (sub_ne_zero.mpr hm)
  have h₀ : D.P D.m = 0 := by simp [P]
  refine D.low_zero (.inr h₀) ?_
  rw [h.upper] at h₀
  apply pos_of_mul_pos_right _ (neg_pos.mpr hw).le
  linear_combination mul_pos D.pp (sq_pos_of_ne_zero ho) + D.odd D.m*h₀

end
end SPR.N9.Twelve.Frame
