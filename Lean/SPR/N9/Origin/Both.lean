import SPR.N9.Origin.Actual
import SPR.N9.Hub.Single
import SPR.N9.Short.Reverse

/-!
# Read the two central pairs twice without choosing new marks
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Bands Ratio Shift

namespace Block

variable (B : Block)

private theorem inverse_pair {u v d x y : ℝ} (hu : 0 < u) (hv : u < v) (hd : v < d)
    (hx : d < x) (hy : x < y) (hf : (x - d) * (y - d) < (d - u) * (d - v))
    (hr : (v⁻¹ - d⁻¹) * (u⁻¹ - d⁻¹) < (d⁻¹ - y⁻¹) * (d⁻¹ - x⁻¹)) : False := by
  have h₁ := hu.trans hv
  have h₂ := h₁.trans hd
  have h₃ := h₂.trans hx
  have h₄ := h₃.trans hy
  have hm := mul_le_mul (hv.trans (hd.trans hx)).le (hd.trans (hx.trans hy)).le h₁.le h₃.le
  have ht := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hf hm (mul_pos hu h₁)
    (mul_pos (sub_pos.mpr (hv.trans hd)) (sub_pos.mpr hd)).le
  field_simp at hr
  linarith only [ht,hr]

theorem no_six (p : Pin B.D 6 false) (q : Pin B.D 6 true) : False := by
  let C : Hub.Block :=
    ⟨Short.Data.flip B.D,Hub.short (Short.Data.flip_valid B.valid),
      Short.Pin.reverse B.valid (by decide) (by decide) (by decide) q,
      Short.Pin.reverse B.valid (by decide) (by decide) (by decide) p,
      Short.Pin.reverse B.valid (by decide) (by decide) (by decide) B.last,
      Short.Pin.reverse B.valid (by decide) (by decide) (by decide) B.late,
      Short.Pin.reverse B.valid (by decide) (by decide) (by decide) B.mid₂,
      Short.Pin.reverse B.valid (by decide) (by decide) (by decide) B.mid⟩
  obtain ⟨A,hA,_⟩ := C.actual (Short.Data.flip_valid B.valid)
  have h := A.separation
  rw [hA] at h
  exact inverse_pair B.raw.up B.raw.uv B.raw.vd B.raw.dx B.raw.xy B.separation h

end Block

end
end SPR.N9.Origin

