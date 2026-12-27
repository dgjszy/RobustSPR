import SPR.N9.Quartet.Regions
import SPR.N9.Quartet.Expansion

/-!
# The large initial position needs only the size-free gain comparison
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem line_pos : 0 < M.line := by
  have hh : M.z / M.A < M.z :=
    div_lt_self M.zp (lt_add_of_pos_right _ M.ap)
  unfold line
  linarith only [M.gp,hh,M.zp]

theorem lower_square {x y : ℝ} (hk : x ≤ M.H) (ht : y ≤ 2 * M.T * M.D)
    (hf : M.line ^ 2 ≤ 8 * (M.A * (-M.X + M.a * x) + M.z + y)) :
    M.line ^ 2 ≤ 8 * M.total := by
  unfold total
  linarith only [ht,hf,mul_le_mul_of_nonneg_left hk (mul_pos M.Ap M.ap).le]

theorem far_square (hm : 2 ≤ M.m) : M.line ^ 2 ≤ 8 * M.total := by
  have he := M.limit_g
  have h₀ := Seal.large hm M.gp (sub_pos.mpr M.gq)
    (show M.m ^ 2 * M.g < 1 + (M.g + (M.q - M.g)) by linarith only [he])
  have hs : M.g + 2 * (M.q - M.g) = M.a := by linarith only [M.eq]
  have hp := M.pp
  have ha := M.Ap
  have hq := M.qp
  have hh : 0 < 2 * (1 + M.q) := by positivity
  refine M.lower_square (x := M.g * M.q / (2 * (1 + M.q)))
    ((div_le_iff₀ hh).mpr (by linarith only [M.cheap]))
    (show 2 * M.g / 3 ≤ 2 * M.T * M.D by linarith only [M.at_end hm]) ?_
  simp only [Seal.far,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,←M.step,
    add_sub_cancel,hs,←show M.A = 1 + M.a from rfl] at h₀
  unfold line X z
  field_simp
  linarith only [h₀]

end Model
end
end SPR.N9.Quartet

