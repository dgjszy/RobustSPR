import SPR.N8.Projection445.Profile

/-!
# A projection cap from the seven common contacts
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

private theorem threshold :
    (1 + cap P.G.y P.G.j) * (P.G.J + P.n) = 2 := by
  have hy := P.G.yp
  have hj := P.G.jp
  unfold cap Geometry.J n
  field_simp
  ring

/-- If the projection passed the midpoint, the earlier parabolic
comparison would already rule out the first seven contacts. -/
theorem upper : 2 * P.U ≤ P.G.J + P.n := by
  by_contra! hi
  have hc := cap_pos P.G.jp P.G.yp
  have hu : 1 < (1 + cap P.G.y P.G.j) * P.U := by
    linarith only [P.threshold, mul_lt_mul_of_pos_left hi (add_pos zero_lt_one hc)]
  have hp := pos_of_mul_pos_right (zero_lt_one.trans hu) (add_pos zero_lt_one hc).le
  have h₁ : -1 < P.Q.e := by
    have h : 0 < 1 + P.Q.e := pos_of_mul_pos_left hp P.Vp.le
    linarith only [h]
  have h₂ : P.Q.e < cap P.G.y P.G.j := by
    apply lt_of_mul_lt_mul_right _ P.Vp.le
    have hh := mul_lt_mul_of_pos_right hu hp
    have hv := mul_le_mul_of_nonneg_left P.variance (add_pos zero_lt_one hc).le
    have hx : P.U = (1 + P.Q.e) * P.V := rfl
    linarith only [hx, hh, hv]
  have h₃ : P.Q.C < cap P.G.y P.G.j + (cap P.G.y P.G.j - 1) * P.Q.e := by
    apply lt_of_mul_lt_mul_right _ P.Vp.le
    have he := P.identity
    unfold σ U at he
    unfold U at hu
    linarith only [he, hu]
  haveI : P.Q.Tight := ⟨h₁, h₂, h₃⟩
  exact Price44.Test.close (inputs P.early (charges P.Q P.A))

theorem Un : P.U < P.n := by linarith only [P.upper, P.Jn]

theorem ξ1 : P.ξ < 1 := (div_lt_one P.np).mpr P.Un

end Profile

end
end SPR.N8.Projection445
