import SPR.N9.SingleScale.Even

/-!
# Inverse - distance consequences of the even - width volume estimate
-/
noncomputable section
namespace SPR.N9.SingleScale

namespace Layout
variable (t : Layout)

/-- Lower bound on the product of two independent fractional distances. -/
def minimum (y : ℝ) := t.a * y^2 / ((1 - t.a * y) * (1 - y))

structure Volumes : Prop where
  lower : 1 + t.a < t.i
  at_i : t.minimum t.I < (1 - t.N / t.I) * (1 - t.X * (1 - t.Z) / t.I)
  at_n : t.minimum t.X < t.M * t.Z
  at_j : t.minimum t.X < t.J * t.Z

theorem product_floor {x B : ℝ} (hx : 1 < x)
    (hp : t.a < (x - t.a) * (x - 1) * B) : t.minimum (1 / x) < B := by
  have ha := sub_pos.mpr (t.aw.trans hx)
  have hh := sub_pos.mpr hx
  have hz := one_pos.trans hx
  have hu : 0 < 1 - t.a * (1 / x) := by
    rw [mul_one_div]
    exact sub_pos.mpr ((div_lt_one hz).mpr (t.aw.trans hx))
  have hv : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one hz).mpr hx)
  rw [minimum,div_lt_iff₀ (mul_pos hu hv)]
  field_simp
  linarith only [hp]

theorem delta_price :
    1 - t.X * (1 - t.Z) / t.I = (t.δ - t.i) / t.δ := by
  rw [z_minus, X, I]
  have hx := t.xp
  have hi := one_pos.trans t.wi
  have hd := t.δp
  field_simp

end Layout

theorem volumes (C : Pole44.Chart) : (readout C).Volumes := by
  let t := readout C
  have hi := relative_volume C C.πi C.iγ C.γν C.first_gain
  have ht := C.πi.trans (C.iu.trans (C.uv.trans (C.vd.trans C.dx)))
  have hg := C.xβ.trans (C.βk.trans C.kγ)
  have hn := relative_volume C ht hg C.γν (gain_x C)
  have hj := relative_volume C ht hg C.γj (gain_x C)
  refine ⟨?_,?_,?_,?_⟩
  · change 1 + rel C C.a < rel C C.i
    have hp := sub_pos.mpr C.τw
    unfold rel
    field_simp
    linarith only [C.first_gap,C.aρ,C.wπ]
  · rw [Layout.delta_price]
    have he : 1 - t.N / t.I = (t.ν - t.i) / t.ν := by
      have hi' := one_pos.trans t.wi
      have hp := t.np
      unfold Layout.N Layout.I
      field_simp
    rw [he]
    apply t.product_floor t.wi
    rw [← mul_assoc _ _ _]
    exact hi
  · apply t.product_floor t.xw
    rw [← mul_assoc _ _ _]
    exact hn
  · apply t.product_floor t.xw
    rw [← mul_assoc _ _ _]
    exact hj

end SPR.N9.SingleScale
end
