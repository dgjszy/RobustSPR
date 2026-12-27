import SPR.N9.OuterPair.Legs

/-!
# Strict increase of the interpolation data

The upper true quartic has its third root after m. Its last two
factors divided by m - t decrease from the first lower contact to x.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Polynomial
variable (C : Chart)

def latePrice (t : ℝ) := (C.γ - t) * (C.δ - t) / (C.m - t)

def firstBlock (t : ℝ) := (t - C.a) * (t - C.b) * (C.m - t)

theorem late_decrease (hs : C.row = 6) : C.latePrice C.x < C.latePrice C.τ := by
  rw [latePrice, latePrice,
    div_lt_div_iff₀ (sub_pos.mpr (C.xh.trans C.hm)) (sub_pos.mpr (C.τh.trans C.hm))]
  have hx := sub_pos.mpr (C.τs.trans (C.sd.trans C.dx))
  linear_combination (C.x - C.τ) * C.late_legs hs

theorem block_head : 0 < C.firstBlock C.τ :=
  mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr C.τa) (sub_neg.mpr C.τb))
    (sub_pos.mpr (C.τh.trans C.hm))

theorem block_body : 0 < C.firstBlock C.x :=
  have bx := C.bc.trans (C.cd.trans C.dx)
  mul_pos (mul_pos (sub_pos.mpr (C.ab.trans bx)) (sub_pos.mpr bx))
    (sub_pos.mpr (C.xh.trans C.hm))

theorem head_charge (hs : C.row = 6) :
    C.lead true true * C.latePrice C.τ < C.E.eval C.τ / C.firstBlock C.τ := by
  rw [lt_div_iff₀ C.block_head]
  apply lt_trans _ C.first_spend
  rw [C.evalF1, mul_assoc, mul_lt_mul_iff_right₀ (C.lp true true)]
  have hm := C.τh.trans C.hm
  have hg := hm.trans (C.mγ hs)
  have hp := C.bc.trans (C.cw.trans (C.wξ.trans C.ξπ))
  have hb := mul_lt_mul (sub_lt_sub_right C.aρ C.τ) (sub_lt_sub_right hp C.τ).le
    (sub_pos.mpr C.τb) (sub_pos.mpr (C.τa.trans C.aρ)).le
  have hv := mul_lt_mul_of_pos_right hb
    (mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans C.γδ)))
  rw [latePrice, firstBlock, mul_comm _ (C.m - C.τ), ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hm).ne']
  linarith only [hv]

theorem body_charge (hs : C.row = 6) :
    C.E.eval C.x / C.firstBlock C.x < C.lead true true * C.latePrice C.x := by
  rw [div_lt_iff₀ C.block_body]
  have hx : 0 < (C.F false).eval C.x := by
    rw [C.evalF0]
    obtain ⟨L,_⟩ := C.lowerFactor
    exact mul_pos (C.lp _ _) (C.capture hs L).low_x
  rw [C.evalE]
  apply lt_trans (sub_lt_self _ hx)
  rw [C.evalF1, mul_assoc (C.lead true true), mul_lt_mul_iff_right₀ (C.lp true true)]
  have hm := C.xh.trans C.hm
  have hg := hm.trans (C.mγ hs)
  have hp := C.bc.trans (C.cw.trans (C.wξ.trans C.ξπ))
  have px := C.πi.trans (C.iu.trans (C.uv.trans (C.vd.trans C.dx)))
  have hb := mul_lt_mul (sub_lt_sub_left C.aρ C.x) (sub_lt_sub_left hp C.x).le
    (sub_pos.mpr px) (sub_pos.mpr (C.ab.trans (hp.trans px))).le
  have hv := mul_lt_mul_of_pos_right hb
    (mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans C.γδ)))
  rw [latePrice, firstBlock, mul_comm _ (C.m - C.x), ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hm).ne']
  linarith only [hv]

/-- The interpolation slope is positive without a common leading coefficient. -/
theorem positive_line (hs : C.row = 6) :
    C.E.eval C.x / C.firstBlock C.x < C.E.eval C.τ / C.firstBlock C.τ :=
  (C.body_charge hs).trans ((mul_lt_mul_of_pos_left (C.late_decrease hs)
    (C.lp _ _)).trans (C.head_charge hs))

end
end SPR.N9.Pole44.Chart
