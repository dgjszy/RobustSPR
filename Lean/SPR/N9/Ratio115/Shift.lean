import SPR.N9.Ratio115.Square

/-!
# Displacement charged at the true root in the original frame
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Ratio115
variable {D : Frame} (F : D.Fifth)

def amp := (F.v-D.r)*(F.v-D.s)/((F.v-D.c)*(F.v-F.ξ))

theorem amp_pos : 0 < F.amp := div_pos
  (mul_pos (sub_pos.mpr (D.rs'.trans F.sv)) (sub_pos.mpr F.sv))
  (mul_pos (sub_pos.mpr F.cv) (sub_pos.mpr F.ξv))

theorem clipped (b : F.Budget) :
    Real.sqrt 3 / 2 * (D.i-D.τ) * ((F.v-F.ε)/F.v) < F.u+F.lost-D.τ := by
  have hh := D.αp.trans (D.ατ.trans D.τη)
  have hh' : -F.ε < F.v := by
    have he := b.gain
    unfold lost at he
    linarith only [he,hh,F.ξv]
  rw [sub_eq_add_neg F.v F.ε,show F.u+F.lost-D.τ = F.u-D.τ+F.lost by ring]
  apply Ratio115.cost (neg_pos.mpr F.e0) hh' (sub_pos.mpr D.τi)
    (sub_lt_sub_right F.iu _) (by linarith only [F.uv,D.αp.trans D.ατ]) b.gain
  have ht : F.u-F.ξ+F.lost < F.v- -F.ε := by
    unfold lost
    linarith only [F.uv,hh]
  exact (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr (by linarith only [hh]))
    (neg_pos.mpr F.e0)).trans (b.shift.trans (mul_lt_mul_of_pos_left ht b.gain))

theorem start_step :
    ((D.τ-D.α)/D.τ) < (F.v-D.α)/F.v := by
  rw [div_lt_div_iff₀ (D.αp.trans D.ατ) F.vp]
  linarith only [mul_pos (sub_pos.mpr F.tv) D.αp]

end
end SPR.N9.Twelve.Frame.Fifth
