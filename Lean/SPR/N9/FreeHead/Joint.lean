import SPR.N9.FreeHead.Slope

/-!
# First price with all three reciprocal terms on the physical chart
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem rδ : C.r < C.δ :=
  C.ra.trans (C.aη.trans (C.ηπ.trans (C.πi.trans
    (C.iv.trans (C.vk.trans (C.kn.trans (C.nN.trans C.Nδ)))))))

theorem expanded_price :
    2 * (C.r - C.z) / (C.η - C.z) + (C.r - C.z) / (C.c - C.z) + 2 * (C.r - C.z) / (C.q - C.z) < 1 := by
  have hr := sub_pos.mpr C.zr
  have hb := C.ra.trans (C.aη.trans C.ηb)
  have hp := FreeHead.first_price hr (sub_lt_sub_right C.ra C.z)
    (sub_lt_sub_right hb C.z) (sub_lt_sub_right C.rδ C.z)
    (by simpa only [sub_sub_sub_cancel_right] using C.front.first)
  have ht := mul_pos two_pos hr
  have h₁ := div_lt_div_of_pos_left ht (sub_pos.mpr C.za) (sub_lt_sub_right C.aη C.z)
  have h₂ := div_lt_div_of_pos_left hr (sub_pos.mpr C.zb) (sub_lt_sub_right C.bc C.z)
  have h₃ := div_lt_div_of_pos_left ht (sub_pos.mpr (C.zr.trans C.rδ))
    (sub_lt_sub_right C.δq C.z)
  exact (add_lt_add (add_lt_add h₁ h₂) h₃).trans hp

/-- Simultaneously retain both the near root η and the far contact q. -/
theorem mass_full :
    C.earlyMass * (2 * (C.c - C.z) + (C.η - C.z) + 2 * (C.c - C.z) * (C.η - C.z) / (C.q - C.z)) < C.s - C.z := by
  have he := sub_pos.mpr C.zη
  have hc := sub_pos.mpr C.zc
  have hq := sub_pos.mpr C.zq
  have hs := sub_pos.mpr (C.zc.trans C.cs)
  have hh := C.expanded_price
  unfold earlyMass
  field_simp at hh ⊢
  linarith only [hh]

theorem mass_slope :
    C.earlyMass * (2 * (C.c - C.z) + (C.η - C.z) + 2 * (C.c - C.z) * (C.η - C.z) / (C.q - C.z)) * (C.i - C.z) <
      (C.c - C.z) * (C.i - C.z) + (C.ξ - C.z) * (C.i - C.c) := by
  linarith only [C.shape_s,mul_lt_mul_of_pos_right C.mass_full (sub_pos.mpr C.zi)]


end SPR.N9.FreePin.Layout
end
