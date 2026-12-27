import SPR.N9.SingleTangent.Volume

/-!
# Three applications of the tangent, with no choice between j and ν
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)
def charged (e y : ℝ) := (t.a * y^2 + e * y) / ((1 - t.a * y) * (1 - y))

structure Tangent (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  at_i : t.charged e t.I < (1 - t.N / t.I) * (1 - t.X * (1 - t.Z) / t.I)
  at_n : t.charged e t.X < t.M * t.Z
  at_j : t.charged e t.X < t.J * t.Z

theorem apply_tangent {e y B : ℝ} (hy : 1 < y)
    (h : t.a + e * y < (y - t.a) * (y - 1) * B) : t.charged e (1 / y) < B := by
  have hp := one_pos.trans hy
  have ha : 0 < 1 - t.a * (1 / y) := by
    rw [mul_one_div]; exact sub_pos.mpr ((div_lt_one hp).mpr (t.aw.trans hy))
  have he := sub_pos.mpr ((div_lt_one hp).mpr hy)
  rw [charged,div_lt_iff₀ (mul_pos ha he)]
  field_simp
  linarith only [h]

end SPR.N9.SingleScale.Layout

namespace SPR.N9.SingleTangent
open SingleScale
variable (C : Pole44.Chart)

theorem three : (readout C).Tangent (fee C) := by
  let t := readout C
  have hi := translated C C.πi C.iγ C.γν (at_i C)
  have ht := C.πi.trans (C.iu.trans (C.uv.trans (C.vd.trans C.dx)))
  have hg := C.xβ.trans (C.βk.trans C.kγ)
  have hn := translated C ht hg C.γν (at_x C)
  have hj := translated C ht hg C.γj (at_x C)
  refine ⟨fee_nonneg C,?_,?_,?_⟩
  · rw [Layout.delta_price]
    have he : 1 - t.N / t.I = (t.ν - t.i) / t.ν := by
      have hv := one_pos.trans t.wi
      have hu := t.np
      unfold Layout.N Layout.I
      field_simp
    rw [he]
    apply t.apply_tangent t.wi
    rw [← mul_assoc _ _ _]
    exact hi
  · apply t.apply_tangent t.xw
    rw [← mul_assoc _ _ _]
    exact hn
  · apply t.apply_tangent t.xw
    rw [← mul_assoc _ _ _]
    exact hj

end SPR.N9.SingleTangent
end
