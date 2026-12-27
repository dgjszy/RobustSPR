import SPR.N9.Plane.Axis

/-!
# The same upper envelope for the two near readings
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin
namespace Link
variable (U : Link)

theorem weight {x : ℝ} (hx : 1 < x) :
    (x + U.P.δ) * (x - U.P.D) <
      (x + U.P.β) * (x - 1 + U.data.k * U.data.a) := by
  have h := mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr U.P.db))
    (add_pos U.P.df (U.P.dp.trans U.P.db))
  have hp := U.βp
  simp only [data]
  field_simp
  linarith only [h]

theorem upper {x : ℝ} (hx : 1 < x) :
    (x + U.P.δ) * x * (x - U.P.D) <
    (x + U.P.β) * (x - U.P.H) ^ 2 * U.data.M (x - 1) := by
  have hp := sub_pos.mpr (U.P.h1.trans hx)
  have he : x - 1 + U.data.h = x - U.P.H := sum _ _
  rw [Data.M,he,show 1 + (x - 1) = x by ring]
  field_simp
  exact U.weight hx

theorem bound_v (h : U.P.Paid) :
    (U.data.v - U.data.z) * (U.data.v - U.data.p) <
    (U.data.v - U.data.c) * (U.data.v + U.data.b) * U.data.M U.data.v := by
  have hx := U.P.c1.trans U.P.cb
  have hb := sub_pos.mpr (U.P.b1.trans hx)
  have h₁ := mul_lt_mul_of_pos_left (U.upper hx) (mul_pos (sub_pos.mpr U.P.cb) hb)
  have h₂ := mul_pos (add_pos (one_pos.trans hx) (U.P.dp.trans U.P.db))
    (pow_pos (sub_pos.mpr (U.P.h1.trans hx)) 2)
  apply lt_of_mul_lt_mul_right _ h₂.le
  change ((U.P.b - 1) - (U.P.σ - 1)) * ((U.P.b - 1) - (U.P.X - 1)) * _ <
    ((U.P.b - 1) - (U.P.C - 1)) * (U.P.b - 1 + (1 - U.P.B)) * U.data.M (U.P.b - 1) * _
  linarith only [h₁,h.second]

theorem bound_u (h : U.P.Paid) :
    (U.data.u - U.data.z) * (U.data.q - U.data.u) * U.data.G <
    U.data.u * (U.data.c - U.data.u) * U.data.M U.data.u := by
  have hx := U.P.u1
  have h₁ := mul_lt_mul_of_pos_left (U.upper hx)
    (mul_pos (sub_pos.mpr U.P.uc) (sub_pos.mpr hx))
  have h₂ := mul_pos (add_pos (one_pos.trans hx) (U.P.dp.trans U.P.db))
    (pow_pos (sub_pos.mpr (U.P.h1.trans hx)) 2)
  rw [U.gain]
  apply lt_of_mul_lt_mul_right _ h₂.le
  change ((U.P.U - 1) - (U.P.σ - 1)) * ((U.P.E - 1) - (U.P.U - 1)) * U.P.Q * _ <
    (U.P.U - 1) * ((U.P.C - 1) - (U.P.U - 1)) * U.data.M (U.P.U - 1) * _
  linarith only [h₁,h.third]

end Link

end
end SPR.N9.Plane
