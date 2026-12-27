import SPR.N9.Twelve.Ray

/-!
# Three readings of a quartic with a nonnegative residual

The two omitted residues have a determined sign on c < d < h < j < l.
-/
namespace SPR.N9.PoleHeight
noncomputable section

def tri (c d j C D J : ℝ) :=
  C / ((c - d) * (c - j)) + D / ((d - c) * (d - j)) + J / ((j - c) * (j - d))

variable {c d j h l : ℝ}

theorem regular (cd : c < d) (dj : d < j) (B C : ℝ) :
    tri c d j (c ^ 2 + B * c + C) (d ^ 2 + B * d + C) (j ^ 2 + B * j + C) = 1 := by
  have h₁ := sub_pos.mpr cd
  have h₂ := sub_pos.mpr dj
  have h₃ := sub_pos.mpr (cd.trans dj)
  unfold tri
  rw [← neg_sub d c, ← neg_sub j c, ← neg_sub j d]
  field_simp
  ring

private theorem pole (cd : c < d) (dj : d < j)
    {x : ℝ} (cx : c ≠ x) (dx : d ≠ x) (jx : j ≠ x) (A : ℝ) :
    tri c d j (A / (c - x)) (A / (d - x)) (A / (j - x)) =
      A / ((c - x) * (d - x) * (j - x)) := by
  have h₁ := sub_pos.mpr cd
  have h₂ := sub_pos.mpr dj
  have h₃ := sub_pos.mpr (cd.trans dj)
  have h₄ := sub_ne_zero.mpr cx
  have h₅ := sub_ne_zero.mpr dx
  have h₆ := sub_ne_zero.mpr jx
  unfold tri
  rw [← neg_sub d c, ← neg_sub j c, ← neg_sub j d]
  field_simp
  ring

private theorem expand (c d j b₁ b₂ b₃ u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    tri c d j (b₁ + u₁ + v₁) (b₂ + u₂ + v₂) (b₃ + u₃ + v₃) =
    tri c d j b₁ b₂ b₃ + tri c d j u₁ u₂ u₃ + tri c d j v₁ v₂ v₃ := by
  unfold tri
  ring

def top (u p m t : ℝ) := (t ^ 2 - 2 * u * t + p) * (t - m) ^ 2

private theorem split_top (hl : h < l) {t : ℝ} (th : t ≠ h) (tl : t ≠ l)
    (u p m : ℝ) :
    let B := h + l - 2 * m - 2 * u
    let C := m ^ 2 + 4 * m * u + p + (h + l) * B - h * l
    top u p m t / ((t - h) * (t - l)) = t ^ 2 + B * t + C +
      (top u p m h / (h - l)) / (t - h) + (top u p m l / (l - h)) / (t - l) := by
  have h₁ := sub_ne_zero.mpr th
  have h₂ := sub_ne_zero.mpr tl
  have h₃ := sub_pos.mpr hl
  dsimp only
  rw [← neg_sub l h]
  field_simp
  unfold top
  ring

/-- The quadratic quotient contributes exactly one. Both pole contributions
are nonpositive, even if the quadratic has a real double zero. -/
theorem bound (cd : c < d) (dh : d < h) (hj : h < j) (jl : j < l)
    (u p m : ℝ) (nh : 0 ≤ top u p m h) (nl : 0 ≤ top u p m l) :
    tri c d j (top u p m c / ((c - h) * (c - l))) (top u p m d / ((d - h) * (d - l)))
      (top u p m j / ((j - h) * (j - l))) ≤ 1 := by
  have hl := hj.trans jl
  have ch := cd.trans dh
  have cl := ch.trans hl
  have dl := dh.trans hl
  have dj := dh.trans hj
  rw [split_top hl ch.ne cl.ne, split_top hl dh.ne dl.ne,
    split_top hl hj.ne' jl.ne, expand, regular cd dj,
    pole cd dj ch.ne dh.ne hj.ne', pole cd dj cl.ne dl.ne jl.ne]
  refine (add_le_of_nonpos_right ?_).trans (add_le_of_nonpos_right ?_)
  · exact div_nonpos_of_nonneg_of_nonpos (div_nonneg nl (sub_nonneg.mpr hl.le))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr cl.le) (sub_nonpos.mpr dl.le)) (sub_nonpos.mpr jl.le))
  · exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos nh (sub_nonpos.mpr hl.le))
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ch.le)
        (sub_nonpos.mpr dh.le)) (sub_nonneg.mpr hj.le))

end
end SPR.N9.PoleHeight
