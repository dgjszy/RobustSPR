import SPR.N9.Room115.Leading

/-!
# The other two early roots sharpen the product bound strictly
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open SPR.N8 Polynomial
variable (D : Axis)

def extra := D.gap*(D.k-D.π)-(D.ρ-D.α)*(D.i-D.ρ)

theorem extra_eq : D.extra = D.rest-D.gap*D.opening := by
  unfold extra rest opening prod gap
  ring

theorem second_diff :
    D.E.eval D.π-D.E.eval D.ρ = D.p*(D.π-D.ρ)*
      (D.extra*(D.n-D.π)-(D.ρ-D.α)*(D.i-D.ρ)*(D.k-D.ρ)) := by
  rw [D.actual,D.actual]
  unfold extra gap
  ring

theorem extra_pos : 0 < D.extra := by
  have he := sub_nonneg.mpr (D.width.mono (D.ap.trans D.ar).le D.rp.le)
  rw [D.second_diff] at he
  replace he := nonneg_of_mul_nonneg_right he (mul_pos D.pp (sub_pos.mpr D.rp))
  have hr := D.rp.trans D.pi
  have hn := D.pi.trans (D.id'.trans D.dn)
  exact pos_of_mul_pos_left ((mul_pos (mul_pos (sub_pos.mpr D.ar) (sub_pos.mpr hr))
    (sub_pos.mpr (hr.trans D.ik))).trans_le (sub_nonneg.mp he)) (sub_pos.mpr hn).le

theorem uniform : D.prod < D.gap*(D.k-D.i+D.gap) := by
  have h := D.extra_pos
  rw [D.extra_eq,opening,rest] at h
  linarith only [h]

end
end SPR.N9.Width115.Axis
