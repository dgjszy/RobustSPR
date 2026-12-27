import SPR.N9.LateMirror.Roots

/-!
# Match the true upper pair at the sixth cell against the lower odd pair at q
-/
namespace SPR.N9.Terminal.Frame
noncomputable section
open Polynomial ArcPair Shift
variable (C : Frame)

/-- Includes the actual ratio of odd and even leading coefficients. -/
def upperTrade := C.lo * C.lead false true / (C.hi * C.lead true true) * C.upperLate
def lowerTrade := C.lo * C.lead false false / (C.hi * C.lead true true) * C.lowerLate C.q

theorem late_n_pos : 0 < C.n := C.origin.trans (C.ωα.trans (C.αρ.trans
  (C.ρc.trans (C.cd.trans (C.dx.trans (C.xk.trans (C.kh.trans C.hn)))))))

theorem upperTrade_pos : 0 < C.upperTrade :=
  mul_pos (div_pos (mul_pos C.lop (C.lead_pos false true))
    (mul_pos C.hp (C.lead_pos true true))) C.upperLate_pos

theorem trade_rise : C.n * C.upperTrade < C.y * C.lowerTrade := by
  have hb : C.lead false true * C.n < C.lead false false * C.q :=
    C.odd_mass.trans (mul_lt_mul_of_pos_left (C.Nδ.trans C.δq) (C.lead_pos false false))
  have he := mul_lt_mul_of_pos_right hb C.upperLate_pos
  have ha := mul_lt_mul_of_pos_left C.late_rise (C.lead_pos false false)
  have hp := mul_pos C.hp (C.lead_pos true true)
  have hc := div_pos C.lop hp
  unfold upperTrade lowerTrade
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [mul_lt_mul_of_pos_left he hc, mul_lt_mul_of_pos_left ha hc]

theorem upper_read :
    C.upperTrade * (C.j - C.y) * (C.y - C.n) =
      (C.l - C.y) * (C.y - C.h) * (C.y - C.γ) * (C.δ - C.y) := by
  have h : (C.sheet true true).eval C.y = 0 := by
    rw [sheet, taylor_eval, Frame.y, sub_add_cancel]
    exact C.six.zero _ _ (by decide) (by decide)
  have he : (C.sheet true true).eval C.y =
      C.Vw.eval C.y * (C.H true).eval C.y + C.Xw.eval C.y * (C.F true).eval C.y := by
    simp only [sheet, Vw, H, Xw, F, taylor_eval, Data.Q, eval_add, eval_mul]
  rw [he, C.high, C.low, C.Hminus, C.Fplus] at h
  have hc := C.cd.trans C.dy
  have hr := sub_pos.mpr (C.late_rc.trans hc)
  have hs := sub_pos.mpr (C.late_sd.trans C.dy)
  have hρ := sub_pos.mpr (C.ρc.trans hc)
  have hπ := sub_pos.mpr (C.late_πK.trans (C.Kv.trans (C.vd.trans C.dy)))
  have hp := C.hp
  have hf := C.lead_pos true true
  unfold upperTrade upperLate earlyLate
  field_simp
  linear_combination -h

theorem lower_read :
    C.lowerTrade * (C.q - C.j) < (C.l - C.q) * (C.q - C.h) * (C.q - C.γ) := by
  have h := C.arc_contacts.2
  change C.lowerTrade * (C.q - C.N) - late C.h C.γ C.j C.l C.q * (C.q - C.δ) = 0 at h
  have hj := C.jp.trans (C.pN.trans (C.Nδ.trans C.δq))
  have hp := mul_pos C.late_n_pos C.upperTrade_pos
  have hl := pos_of_mul_pos_right (hp.trans C.trade_rise) C.late_y_pos.le
  have ht : C.lowerTrade < late C.h C.γ C.j C.l C.q := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr C.δq).le
    linarith only [h, mul_pos hl (sub_pos.mpr C.Nδ)]
  unfold late arc at ht
  rw [sub_sub_sub_cancel_right, sub_add_sub_cancel, sub_add_sub_cancel] at ht
  exact (lt_div_iff₀ (sub_pos.mpr hj)).mp ht

end
end SPR.N9.Terminal.Frame
