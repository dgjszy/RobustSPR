import SPR.N8.Gain33.Select

/-!
# Realizing the reduced numerator as a smaller slope
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

namespace Ticket

variable {B : Scene} {r : Input ℝ} (T : Ticket B r)

include T

theorem weighted {g : ℝ} (h : g = r.G / r.H) :
    g * (1 + B.ν * B.L) * (B.z * r.M) ≤
      (B.z - g) * (r.X * (B.z + B.L) - r.M * B.z) := by
  have hn := T.valid.zp
  have hm := T.mp
  have he := T.valid.lp
  have hx := T.xp
  have hν := T.valid.νp
  rw [T.ratio, eq_div_iff (by positivity)] at h
  have hh := T.small
  rw [T.z, T.L] at hh
  linarith only [h, mul_le_mul_of_nonneg_left hh hn.le]

theorem gz : r.G / r.H < B.z := by
  have h := T.weighted (g := r.G / r.H) rfl
  have h₁ := add_pos one_pos (mul_pos T.valid.νp T.valid.lp)
  have h₂ := mul_pos T.valid.zp T.mp
  have h₃ := T.ap.trans_le T.small
  rw [T.z, T.L] at h₃
  exact sub_pos.mp (pos_of_mul_pos_left ((mul_pos (mul_pos T.pos h₁) h₂).trans_le h) h₃.le)

/-- At any row the lower slope can be chosen to give the desired pole
exactly. This also works when the correction is zero. -/
theorem choose :
    ∃ X : ℝ, X ≤ B.price ∧ 1 < X * (B.z + B.L) ∧
      B.z * (X * (B.z + B.L) - 1) / (X * (B.z + B.L) + B.ν * B.L) = r.G / r.H := by
  let g := r.G / r.H
  have hz := T.valid.zp
  have hl := T.valid.lp
  have hg : 0 < g := T.pos
  have hν := mul_pos T.valid.νp hl
  have hp := sub_pos.mpr T.gz
  have hm := T.mp
  let y := g * (1 + B.ν * B.L) / (B.z - g)
  have hy : 0 < y := div_pos (mul_pos hg (add_pos one_pos hν)) hp
  have h : y * (B.z - g) = g * (1 + B.ν * B.L) := div_mul_cancel₀ _ hp.ne'
  have hh := add_pos hz hl
  have h₁ : 1 + y ≤ B.price * (B.z + B.L) := by
    have he := T.weighted (g := g) rfl
    have ht := T.price
    rw [T.z] at ht
    apply le_of_mul_le_mul_right _ (mul_pos (show 0 < B.z - g from hp) (mul_pos hz hm))
    linear_combination he + (B.z - g) * (B.z + B.L) * ht + B.z * r.M * h
  refine ⟨(1 + y) / (B.z + B.L), (div_le_iff₀ hh).mpr h₁, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hh.ne']
    exact lt_add_of_pos_right _ hy
  · rw [div_mul_cancel₀ _ hh.ne', div_eq_iff (add_pos (add_pos one_pos hy) hν).ne']
    change _ = g * _
    linarith only [h]

end Ticket

end
end SPR.N8.Gain33
