import SPR.N9.Pane.Directed

/-!
# One-sided estimates for fifth powers and cube roots
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic

theorem cube_le (a : ℕ) : val (Cell.cube a)^3 ≤ val a := by
  let x := Cell.cubeGuess a
  have h : val (Cell.cube a) ≤ val x := vle.mpr (min_le_left _ _)
  have hi : val (Cell.cube a) ≤ val (quot a (high x x)) := vle.mpr (min_le_right _ _)
  have hx := (mul_le_mul h h (nn _) (nn _)).trans (ceil_prod x x)
  rw [show val (Cell.cube a)^3 = val (Cell.cube a)*(val (Cell.cube a)*val (Cell.cube a)) by ring]
  exact (mul_le_mul hi hx (mul_nonneg (nn _) (nn _)) (nn _)).trans (floor_div _ _)

theorem fifth_le {a : ℕ} {x : ℝ} (h : Lo a x) : Lo (Cell.fifth a) (x^5) := by
  rw [show x^5=x^2*x^2*x by ring]
  exact (h.square.mul h.square).mul h

theorem factor_le {a : ℕ} {x : ℝ} (h : Lo a x) (hu : x < 1) :
    Lo (Cell.factor a) ((2-x)^2/(4*(1-x))) := by
  have he := (h.comp hu.le).times 4
  norm_num only [Nat.cast_ofNat] at he
  apply (Lo.one.add (h.square.div he (mul_pos (by norm_num) (sub_pos.mpr hu)))).to
  have ht := sub_pos.mpr hu
  field_simp
  linarith only

theorem sharp {a : ℕ} {x : ℝ} (hx : 0 < x) (h : val a < x^3) : Lo (Cell.cube a) x :=
  (lt_of_pow_lt_pow_left₀ 3 hx.le ((cube_le a).trans_lt h)).le

end
end SPR.N9.Pane
