import SPR.N8.Intersection.Transfer

/-!
# The strict terminal square at the auxiliary intersection
-/

namespace SPR.N8.Intersection

noncomputable section

namespace Model

variable (M : Model)

/-- The comparison (241), in the unscaled coordinates. -/
def Conclusion : Prop :=
  0 < M.g ∧ M.g < M.Z ∧ 0 < M.R ∧ 0 < M.S ∧
    Real.sqrt (M.S * M.g * (1 + M.L / M.U) / (M.L - M.D)) +
    Real.sqrt (M.C / M.D * (M.L + M.g)) <
    Real.sqrt (M.R * M.L * (1 - M.g / M.U) / (M.D + M.g))

open Reverse567

/-- Use the square inequality with the auxiliary masses. -/
theorem root {d r : ℝ} (H : M.Reading d r) : M.Conclusion := by
  obtain ⟨hr, hs, hc⟩ := H.masses
  have hu := sub_pos.mpr ((div_lt_one M.up).mpr (M.gz.trans_le M.zu))
  have hv := add_pos zero_lt_one (div_pos M.lp M.up)
  let T : Square := ⟨M.R * (1 - M.g / M.U), M.S * (1 + M.L / M.U), M.g, M.L, M.P, M.D, M.Q,
    mul_pos hr hu, mul_pos hs hv, M.gp, M.pp, M.pd, M.dq, M.ql⟩
  have hh : M.C < T.total := by
    refine hc.trans_eq ?_
    dsimp only [a, b, Square.total, T]
    ring
  have ht := T.root (M.cp.trans hh)
  have hj := Real.sqrt_lt_sqrt (mul_pos (add_pos M.lp M.gp) M.cp).le
    (mul_lt_mul_of_pos_left hh (add_pos M.lp M.gp))
  have hs' := (add_lt_add_right hj (Real.sqrt T.J)).trans ht
  refine ⟨M.gp, M.gz, hr, hs, ?_⟩
  have hd := M.dp
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_pos.mpr hd).le
  rw [mul_add, ← Real.sqrt_mul hd.le, ← Real.sqrt_mul hd.le, ← Real.sqrt_mul hd.le]
  convert hs' using 2
  · congr 1
    dsimp only [Square.J, T]
    ring
  · congr 1
    field_simp
  · dsimp only [Square.I, T]
    ring

end Model
end
end SPR.N8.Intersection
