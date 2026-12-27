import SPR.N9.Quartet.FarSquare

/-!
# Two payments used in the small-position square
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


def H₀ := 8 * M.p * M.Q * M.G / (M.m * (8 + 17 * M.Q))

def J₀ := M.m ^ 2 * M.G * (4 * M.p + (8 - M.m) * M.Q - 4 * M.p * M.G) / (2 * M.p ^ 2 * (M.p + M.Q))

theorem H₀_bound (hm : M.m < 2) : M.H₀ ≤ M.H := by
  have hp := M.mp
  have hq := M.Qp
  rw [H₀,div_le_iff₀ (by positivity)]
  unfold G Q
  linarith only [M.raised hm.le]

theorem J₀_eq : M.J₀ = 2 * M.m ^ 2 * M.g / (1 + M.q) * M.L₀ := by
  have hp := M.pp
  have hq := M.qp
  unfold J₀ Q G L₀
  field_simp
  ring

theorem J₀_bound : M.J₀ ≤ 2 * M.T * M.D := by
  have hg := M.gp
  have hq := M.qp
  have hm := M.mp
  have h : 2 * M.m ^ 2 * M.g / (1 + M.q) ≤ 2 * M.T := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [M.growth,mul_pos (mul_pos (sq_pos_of_pos hm) hg) M.tp]
  rw [M.J₀_eq]
  exact (mul_le_mul_of_nonneg_left M.base (by positivity)).trans
    (mul_le_mul_of_nonneg_right h M.Dp.le)

theorem Bp : 0 < M.B := add_pos M.pp M.lp

theorem unit_map :
    M.line = (M.G + 5 * M.m) / M.p - M.m / M.B ∧
    M.A * (-M.X + M.a * M.H₀) = (M.B / M.p) * ((M.m - M.G + M.l * M.H₀) / M.p) := by
  have hp := M.pp
  have ha := M.Ap
  have hb := M.Bp
  have he : M.B = M.p * M.A := by unfold B l A; ring
  unfold line X z
  rw [he]
  unfold G l
  constructor
  · field_simp
  field_simp
  ring

end Model
end
end SPR.N9.Quartet

