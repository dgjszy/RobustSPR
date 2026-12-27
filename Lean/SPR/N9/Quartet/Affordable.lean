import SPR.N9.Quartet.FirstInput

/-!
# All positive deficits allow the comparison of corrected derivatives
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem funded : 0 ≤ M.z - M.g + 2 * M.T + M.a * M.J / 2 := by
  rcases le_total 2 M.m with hm|hm
  · exact M.funded_big hm
  by_contra! hj
  have h := M.step_t hj
  apply Seal.incompatible M.mp ((mul_pos M.pp M.tp).trans h) M.dp M.Yp
    (show M.p = 1 + M.m by linarith only [M.step]) _ _ _ rfl (M.first_sign hm h)
    (M.second_sign h) (M.scaled_growth h)
  · unfold t
    ring
  · unfold Q G Y
    ring
  unfold l G Y
  rw [M.eq]
  ring

theorem positive : 0 < M.m + M.k := (M.derivative M.funded).1

theorem bp : 0 < M.b := div_pos M.positive M.pp

theorem negative : Scalar.phi M.m M.p M.k M.q M.a M.g M.T M.r M.J < 0 :=
  (M.derivative M.funded).2

end Model
end
end SPR.N9.Quartet

