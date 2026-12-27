import SPR.N9.Pair115.Read

/-!
# Keep the true last two factors in the distance test
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Budget115

def move (t : ℝ) := (D.d-t)/(D.m-t)*((D.β-t)/(D.m-t))

theorem snu : D.s < D.ν := D.sβ'.trans (D.βh.trans D.hν)
theorem sj' : D.s < D.j := D.sm'.trans D.mj

theorem moved_pos : 0 < D.move D.s :=
  mul_pos (div_pos (sub_pos.mpr D.sd) (sub_pos.mpr D.sm'))
    (div_pos (sub_pos.mpr D.sβ') (sub_pos.mpr D.sm'))

theorem rising_cost : D.move D.s < D.move D.r := by
  have e (u : ℝ) (hs : D.s < u) (hu : u < D.m) :
      (u-D.s)/(D.m-D.s) < (u-D.r)/(D.m-D.r) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr D.sm') (sub_pos.mpr (D.rs'.trans D.sm'))]
    linarith only [mul_pos (sub_pos.mpr D.rs') (sub_pos.mpr hu)]
  have hβ := D.βh.trans D.hm
  have hd := D.dx.trans (D.xβ.trans hβ)
  have h₁ := div_pos (sub_pos.mpr D.sβ') (sub_pos.mpr D.sm')
  have h₂ := div_pos (sub_pos.mpr (D.rs'.trans D.sd)) (sub_pos.mpr (D.rs'.trans D.sm'))
  exact mul_lt_mul (e _ D.sd hd) (e _ D.sβ' hβ).le h₁ h₂.le

def headed (t : ℝ) := D.firstPart t * (D.ν-t) * (D.j-t)

theorem last_r_pos : 0 < D.headed D.r :=
  mul_pos (mul_pos D.r_positive (sub_pos.mpr (D.rs'.trans D.snu)))
    (sub_pos.mpr (D.rs'.trans D.sj'))

theorem settled (t : ℝ) :
    D.p * D.firstPart t * D.lastPart t = D.p * D.move t * D.headed t := by
  unfold lastPart move headed
  ring

end
end SPR.N9.Twelve.Frame
