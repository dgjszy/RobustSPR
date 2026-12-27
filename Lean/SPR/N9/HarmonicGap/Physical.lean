import SPR.N9.HarmonicGap.Factors
import SPR.N9.MeanRate.Physical

/-!
# The late harmonic restriction on both single charts

Use the lower quadratic only at the same h,l. The bound uses no
order between the two poles j and ν.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 HarmonicGap
variable (C : Chart)

def displacement := shift C.x C.h C.l C.γ

theorem displacement_pos (hs : C.row = 6) : 0 < C.displacement :=
  mul_pos (div_pos (sub_pos.mpr (C.hm.trans (C.mγ hs))) (sub_pos.mpr (C.γj.trans C.jl)))
    (div_pos (sub_pos.mpr (C.xh.trans C.hl)) (sub_pos.mpr C.xh))

theorem shifts (hs : C.row = 6) :
    C.displacement ^ 2 * C.post C.l < C.post C.h := by
  have hh := C.hm.trans (C.mγ hs)
  have hf := step (le_refl C.x) C.xh hh C.γj C.jl
  have hg := step C.xβ.le C.βh hh C.γν C.νl
  have hp := div_pos (sub_pos.mpr C.νl) (sub_pos.mpr (C.βh.trans C.hl))
  have hw := mul_lt_mul hf hg.le (mul_pos (C.displacement_pos hs) hp)
    (div_pos (sub_pos.mpr C.hj) (sub_pos.mpr C.xh)).le
  rw [post,post,← neg_sub C.j C.h,← neg_sub C.ν C.h,neg_div,neg_div,neg_mul_neg]
  convert hw using 1
  unfold displacement
  ring

theorem harmonic_square (hs : C.row = 6) :
    C.headPrice C.h * C.displacement ^ 2 < 1 := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  have hh := C.late_budget hn
  have he : C.headPrice C.h * C.post C.h < C.post C.l := by
    have hp := C.last_cost.1
    apply lt_of_mul_lt_mul_left _ (C.prices_pos (le_refl C.h)).1.le
    exact hh.trans (mul_lt_mul (decrease C.dx C.xh C.hl)
      (mul_le_of_le_one_left hp.le (C.head_price C.hl.le).2.le)
      (mul_pos (C.head_price C.hl.le).1 hp) (C.prices_pos (le_refl C.h)).1.le)
  apply lt_of_mul_lt_mul_right _ C.last_cost.1.le
  rw [one_mul,mul_assoc]
  exact (mul_lt_mul_of_pos_left (C.shifts hs) (C.head_price le_rfl).1).trans he

/-- A rational version of the same bound. -/
theorem harmonic_gap (hs : C.row = 6) :
    (C.h - C.c) * (C.γ - C.h) * (C.l - C.x) <
      (C.h - C.τ) * (C.h - C.x) * (C.l - C.γ) := by
  have hu := sub_pos.mpr C.τh
  have hv := sub_pos.mpr C.xh
  have hw := sub_pos.mpr (C.γj.trans C.jl)
  have hb := div_pos (sub_pos.mpr (C.cd.trans C.dh)) hu
  have hf : (C.h - C.c) / (C.h - C.τ) * C.displacement < 1 := by
    have hp : ((C.h - C.c) / (C.h - C.τ)) ^ 2 < C.headPrice C.h := by
      rw [sq,headPrice]
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (sub_lt_sub_left C.ηc _) hu) hb
    by_contra! h
    have hn := (mul_lt_mul_of_pos_right hp (pow_pos (C.displacement_pos hs) 2)).trans
      (C.harmonic_square hs)
    rw [← mul_pow] at hn
    exact (not_lt_of_ge (one_le_pow₀ h)) hn
  unfold displacement shift at hf
  field_simp at hf
  convert hf using 1
  ring

end
end SPR.N9.Pole44.Chart
