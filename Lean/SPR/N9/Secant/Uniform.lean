import SPR.N9.Secant.Remainder

/-!
# A secant bound using the sixth original node instead of the unknown extremizer
-/

namespace SPR.N9.Secant

noncomputable section


open Pencil Split

variable {M : Face}

/-- Largest of the four normalized high positions in the reciprocal orientation. -/
abbrev sixth (M : Face) := pos M (row M 6 (by decide))

def threshold (M : Face) := 1 - sixth M * y M * (1 - (low M).floor)

namespace Peak
variable (p : Peak M)

theorem extremizer : p.x ≤ sixth M := by
  exact div_le_div_of_nonneg_left (ip M).le (row M 6 (by decide)).tp
    (M.strict.monotone p.hj)

theorem sharp :
    1 - p.x * y M * (1 - (low M).floor) + Middle.inverseMax M * p.upper +
      p.x / (y M - p.x) * fifth (M := M) < Middle.inverseMax M := by
  linarith only [p.decompose,p.bend_nonneg,p.chain.2.2.1]

include p in
theorem uniform : threshold M < Middle.inverseMax M := by
  have ha := mul_le_mul_of_nonneg_right p.extremizer
    (mul_pos (p.xp.trans p.gap) (sub_pos.mpr (low M).floor_lt)).le
  unfold threshold
  linarith only [ha,p.sharp,mul_pos (Middle.inv_pos M) p.upper_pos,
    mul_pos (div_pos p.xp (sub_pos.mpr p.gap)) (fifth_pos M)]

end Peak

theorem reserve (M : Face) :
    (low M).floor < threshold M ∧ threshold M < Middle.inverseMax M ∧
      threshold M * (17 / 12) < Middle.cost M := by
  obtain ⟨p⟩ := exists_peak M
  refine ⟨?_,p.uniform,(mul_lt_mul_of_pos_right p.uniform (by norm_num : (0:ℝ) < 17 / 12)).trans
    (Middle.both M).2.1⟩
  have hs : sixth M * y M < 1 :=
    (mul_lt_of_lt_one_left (pp M _) (small M _)).trans (small M _)
  unfold threshold
  linarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr (low M).floor_lt)]

end
end SPR.N9.Secant

