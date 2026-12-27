import SPR.N9.Fold.Form

/-!
# Divided denominator by telescoping the cubic power
-/
namespace SPR.N9.Fold
noncomputable section

theorem reach_id (v a b h Y D : ℝ) :
    let y := v * a
    let U := a + b * D
    let V := a + h * D
    let P := y + b * D
    let J := y + h * D
    let L := D + y * Y
    let M := D + a * Y
    (1 - v) * reach v a U V P J L M Y =
      U * V * L ^ 3 - v * P * J * M ^ 3 := by
  dsimp only
  generalize hb : b * D = c
  generalize hh : h * D = k
  generalize hl : D + v * a * Y = L
  generalize hm : D + a * Y = M
  have he : M - L = a * (1 - v) * Y := by rw [← hl,← hm]; ring
  unfold reach
  linear_combination v * (v * a + c) * (v * a + k) * (M ^ 2 + M * L + L ^ 2) * he
end
end SPR.N9.Fold
