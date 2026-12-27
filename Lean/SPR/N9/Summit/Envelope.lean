import SPR.N9.Summit.Pre

/-!
# The common upper envelope after clamping at zero
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

variable (hh : 1 / 2 < 1 - U.P.H)

theorem weight {x : ℝ} (hx : 1 < x) :
    (x + U.P.δ) * (x - U.P.D) <
    (x + U.P.β) * (x - 1 + U.k * (1 - U.P.D)) := by
  have h := mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr U.P.db))
    (add_pos U.P.df (U.P.dp.trans U.P.db))
  have hp := U.βp
  unfold k
  field_simp
  linarith only [h]

theorem upper {x : ℝ} (hx : 1 < x) :
    (x + U.P.δ) * x * (x - U.P.D) <
    (x + U.P.β) * (x - U.P.H) ^ 2 * (U.pre hh).M (x - 1) := by
  have hp := sub_pos.mpr (U.P.h1.trans hx)
  have he : x - 1 + (U.pre hh).h = x - U.P.H := sum _ _
  rw [Source.M,he,show 1 + (x - 1) = x by ring]
  have := one_pos.trans hx
  field_simp
  exact U.weight hx

theorem late :
    (U.P.b - 1 - U.z) * (U.P.b - U.P.X) <
    (U.P.b - U.P.C) * (U.P.b - U.P.B) * (U.pre hh).M (U.P.b - 1) := by
  have hx := U.P.c1.trans U.P.cb
  have hb := sub_pos.mpr (U.P.b1.trans hx)
  have h₁ := mul_lt_mul_of_pos_left (U.upper hh hx) (mul_pos (sub_pos.mpr U.P.cb) hb)
  have h₂ := mul_pos (add_pos (one_pos.trans hx) (U.P.dp.trans U.P.db))
    (pow_pos (sub_pos.mpr (U.P.h1.trans hx)) 2)
  have h₃ := mul_le_mul_of_nonneg_right U.wz (mul_pos (sub_pos.mpr U.xb) h₂).le
  apply lt_of_mul_lt_mul_right _ h₂.le
  linarith only [h₁,U.second,h₃]

theorem early :
    (U.P.U - 1 - U.z) * (U.P.E - U.P.U) * (U.pre hh).G <
    (U.P.U - 1) * (U.P.C - U.P.U) * (U.pre hh).M (U.P.U - 1) := by
  have hx := U.P.u1
  have h₁ := mul_lt_mul_of_pos_left (U.upper hh hx)
    (mul_pos (sub_pos.mpr U.P.uc) (sub_pos.mpr hx))
  have h₂ := mul_pos (add_pos (one_pos.trans hx) (U.P.dp.trans U.P.db))
    (pow_pos (sub_pos.mpr (U.P.h1.trans hx)) 2)
  have h₃ := mul_le_mul_of_nonneg_right U.wz
    (mul_pos h₂ (mul_pos (sub_pos.mpr (U.P.uc.trans (U.P.cb.trans U.P.be))) U.P.Qp)).le
  rw [U.gain hh]
  apply lt_of_mul_lt_mul_right _ h₂.le
  linarith only [h₁,U.third,h₃]

end Scene
end
end SPR.N9.Summit
