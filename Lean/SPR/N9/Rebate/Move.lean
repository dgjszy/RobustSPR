import SPR.N9.Rebate.Angle
import SPR.N9.Summit.Pre

/-!
# Recover a homogeneous test and change affine coordinates
-/
namespace SPR.N9.Rebate
noncomputable section

open RatioCost

theorem tilted (U : Summit.Scene) :
    1 - U.P.D < tilt U.P.B U.P.H U.P.D U.P.σ U.P.C U.P.δ U.P.β := by
  have h := (U.band.factor (U.band.at'.trans U.band.tb) U.band.bh U.band.h1).mp
    U.band.pushed
  simp only [Crest.Descent.test,Crest.Descent.extra,Summit.Scene.band,
    Summit.Scene.sum,sub_sub_sub_cancel_left,sub_sub_sub_cancel_right,
    Summit.Scene.k,Summit.Scene.μ] at h
  rw [extra_eq U.P.dp U.P.db] at h
  exact h

theorem tilt_shift (T : Shift) (B H D S C δ β : ℝ) :
    1 - T.Y D < tilt (T.Y B) (T.Y H) (T.Y D) (T.Y S) (T.Y C) (T.N δ) (T.N β) ↔
      1 - D < tilt B H D S C δ β := by
  have hβ : T.N β - T.N δ = (β - δ) / T.w := by
    rw [Shift.N,Shift.N,← sub_div,add_sub_add_right_eq_sub]
  have hw := T.wp
  simp only [tilt,extra,T.diff,T.below,T.sum,hβ,div_div_div_cancel_right₀ hw.ne']
  conv_rhs => rw [← div_lt_div_iff_of_pos_right hw]
  ring

end
end SPR.N9.Rebate
