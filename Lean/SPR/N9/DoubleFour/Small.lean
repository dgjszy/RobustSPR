import SPR.N9.DoubleFour.Early

/-!
# Polynomial cancellation below the half threshold
-/

namespace SPR.N9.DoubleFour

noncomputable section


namespace Window
variable (F : Window)

theorem above_half : 1/2 < F.s := by
  by_contra! hs
  have hd : 3/4 ≤ F.D := by
    linarith only [F.ss,hs,mul_le_mul_of_nonneg_left hs F.sp.le]
  let p := F.U*(2*F.D-1-F.U)
  let q := (1-F.U)*(F.D-F.U)
  have hp : 0 < p := mul_pos F.up (by linarith only [hd,F.third])
  have hq : 0 < q := mul_pos (sub_pos.mpr F.uw) (sub_pos.mpr F.ud)
  have h₀ : (q+p)*F.M < (1+2*F.U)*q-p := by
    have h := F.read_early
    have := sub_pos.mpr F.ud
    have := sub_pos.mpr F.uw
    have := F.mp
    field_simp at h
    unfold q p
    linarith only [h]
  have h₁ : 0 < ((1+2*F.U)*q-p)*(1-F.U)-(q+p)*F.limit := by
    apply sub_pos.mpr
    exact (mul_lt_mul_of_pos_left F.limit_lt (add_pos hq hp)).trans
      (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h₀ (sub_pos.mpr F.uw))
  let H := (1+F.U)*(F.s^2+F.s)-(1-F.U)-2*F.U^2*(1-F.U)
  have he : ((1+2*F.U)*q-p)*(1-F.U)-(q+p)*F.limit =
      2*(F.D-F.U)*(F.s*H - F.U^2*(1-F.U)*(1-2*F.s)) := by
    unfold q p limit H
    rw [show F.D = 1 - F.s^2 by linarith only [F.ss]]
    ring
  have hh : H < 0 := F.barrier hs
  have hn := mul_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num : (0:ℝ)<2)
    (sub_pos.mpr F.ud)).le (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos F.sp.le hh.le).trans
        (mul_nonneg (mul_nonneg (sq_nonneg F.U) (sub_pos.mpr F.uw).le)
          (by linarith only [hs] : 0 ≤ 1-2*F.s))))
  exact not_lt_of_ge hn (he ▸ h₁)

end Window

end
end SPR.N9.DoubleFour

