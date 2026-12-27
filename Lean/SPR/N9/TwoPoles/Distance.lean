import SPR.N9.TwoPoles.Income

/-!
# A strict distance test at the smaller outer root, including a tie
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

def nearest := min C.j C.ν

theorem nearest_ok : C.outside C.nearest :=
  ⟨lt_min C.hj C.hν, (min_le_left _ _).trans_lt C.jδ⟩

private theorem early_rise {a h t v : ℝ} (ha : a < h) (hh : h < t) (hv : t ≤ v) :
    (t-h)/(t-a) ≤ (v-h)/(v-a) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (ha.trans hh)) (sub_pos.mpr ((ha.trans hh).trans_le hv))]
  linear_combination mul_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr ha).le

private theorem late_rise {a h t v : ℝ} (ha : v < a) (hh : h < t) (hv : t ≤ v) :
    (t-h)/(a-t) ≤ (v-h)/(a-v) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hv.trans_lt ha)) (sub_pos.mpr ha)]
  linear_combination mul_nonneg (sub_nonneg.mpr hv)
    (sub_pos.mpr (hh.trans (hv.trans_lt ha))).le

theorem distance_bound {L : Twin.Pair} (h : C.Fact L) :
    C.distance C.nearest < (C.h-C.y)/(C.nearest-C.y) := by
  obtain ⟨t,ht,hg⟩ := C.late_bill h
  have hv : C.nearest ≤ t := ht.1
  have hh := C.nearest_ok.1
  have hd := ht.2.trans_lt (max_lt C.jδ C.νo.2)
  have hw := C.weighted ⟨hh.trans_le hv,hd⟩ hg
  have hlo := early_rise (C.ry.trans C.yh) hh hv
  have ht₁ := early_rise C.τh hh hv
  have htt := late_rise (hd.trans (C.δp.trans C.pl)) hh hv
  have hν := late_rise (hd.trans C.δn) hh hv
  refine (add_le_add (add_le_add (add_le_add hlo ht₁) htt) hν).trans_lt (hw.trans_le ?_)
  exact div_le_div_of_nonneg_left (sub_pos.mpr C.yh).le
    (sub_pos.mpr (C.yh.trans hh)) (sub_le_sub_right hv _)

/-- The third weak even root is in the upper half even in the original coordinates. -/
theorem front_shift {L : Twin.Pair} (h : C.Fact L) :
    C.nearest+C.τ < 2*C.h := by
  have hn := C.nearest_ok
  have hp := sub_pos.mpr hn.1
  have ht := sub_pos.mpr (C.τh.trans hn.1)
  have h₁ := div_pos hp (sub_pos.mpr (hn.2.trans (C.δp.trans C.pl)))
  have h₂ := div_pos hp (sub_pos.mpr (hn.2.trans C.δn))
  have h₃ := div_lt_div_of_pos_left hp (sub_pos.mpr (C.ry.trans (C.yh.trans hn.1)))
    (sub_lt_sub_left C.τr C.nearest)
  have h₄ := (div_lt_one (sub_pos.mpr (C.yh.trans hn.1))).mpr
    (sub_lt_sub_right hn.1 C.y)
  have he := (C.distance_bound h).trans h₄
  unfold distance at he
  have hf : 2*((C.nearest-C.h)/(C.nearest-C.τ)) < 1 := by linarith only [he,h₁,h₂,h₃]
  rw [← mul_div_assoc,div_lt_one ht] at hf
  linarith only [hf]

end
end SPR.N9.Pole44.Chart
