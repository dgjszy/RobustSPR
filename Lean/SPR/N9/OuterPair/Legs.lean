import SPR.N9.OuterPair.Joint
import SPR.N9.TwelveSingle.Initial

/-!
# The actual pair of upper roots fits inside two earlier distances
-/

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

/-- The two true late legs are controlled simultaneously, even if j and ν coincide. -/
theorem late_legs (hs : C.row = 6) :
    (C.γ - C.m) * (C.δ - C.m) < (C.m - C.τ) * (C.m - C.x) := by
  obtain ⟨L, h⟩ := C.lowerFactor
  have hc := C.joint_cost h
  have he := (Single.bounds C h).2
  have h₁ : C.γ - C.m < min C.j C.ν - C.h :=
    sub_lt_sub (lt_min C.γj C.γν) C.hm
  have h₂ : C.δ - C.m < 2 * (max C.j C.ν - C.h) + (C.h - C.y) := by
    linarith only [C.δp, he, C.hm, le_max_left C.j C.ν]
  have hm := C.mγ hs
  have ht := (sub_pos.mpr hm).trans h₁
  have hb := sub_pos.mpr (hm.trans C.γδ)
  apply (mul_lt_mul h₁ h₂.le hb ht.le).trans
  exact hc.trans (mul_lt_mul (sub_lt_sub_right C.hm _)
    (sub_lt_sub C.hm C.xy).le (sub_pos.mpr C.yh)
    (sub_pos.mpr (C.τh.trans C.hm)).le)

end
end SPR.N9.Pole44.Chart
