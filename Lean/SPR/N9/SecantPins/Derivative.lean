import SPR.N9.SecantPins.Portion

/-!
# Derivatives on a closed interval with no zero in the denominator
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem part_rate {t : ℝ} (ht : t ∈ Icc C.u C.v) :
    Rate t (part C) (numeratorRate C t) := by
  have hw : Rate t (fun z => (E C).eval z) (Middle.slope (E C) t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (Wpos ht).ne']
    exact (E C).hasDerivAt _
  have hl {a : ℝ} (h : t ≠ a) : Rate t (fun z => z-a) (1/(t-a)) := by
    unfold Rate
    rw [mul_one_div,div_self (sub_ne_zero.mpr h)]
    exact (hasDerivAt_id' _).sub_const _
  have hr := C.ra.trans ((au C).trans_le ht.1)
  have hs := C.su.trans_le ht.1
  have hh := ht.2.trans_lt (vh C)
  have he := ht.2.trans_lt ((vq C).trans C.ql)
  have hx := (Rate.constant C.hi).mul
    ((((hl hr.ne').mul (hl hs.ne')).mul (hl hh.ne)).mul (hl he.ne))
  unfold part
  simp_rw [C.high]
  convert hx.mul hw using 1
  unfold numeratorRate left right
  rw [← neg_sub t C.h,← neg_sub t C.l]
  simp only [div_neg]
  ring

theorem square_rate {t : ℝ} (ht : t ∈ Icc C.u C.v) :
    Rate t (big C) (squareRate C t) := by
  have ha := (au C).trans_le ht.1
  have hb := (C.bs.trans C.su).trans_le ht.1
  have hp := ht.2.trans_lt (vp C)
  have hq := ht.2.trans_lt (vq C)
  change Rate t (fun z => (source C).big.eval z) _
  simp_rw [(source C).square]
  convert! (Rate.constant _).mul ((((Rate.linear ha.ne').mul (Rate.linear hb.ne')).mul
    (Rate.linear hp.ne)).mul (Rate.linear hq.ne)).square using 1
  unfold squareRate left right
  rw [← neg_sub t C.p,← neg_sub t C.q]
  simp only [div_neg]
  ring

theorem portion_rate {t : ℝ} (ht : t ∈ Icc C.u C.v) :
    HasDerivAt (portion C) (portion C t * speed C t) t := by
  have hp := (big_pos C ht).ne'
  have hn := part_rate C ht
  have hd := square_rate C ht
  unfold Rate at hn hd
  convert! hn.div hd hp using 1
  unfold portion speed
  field_simp

end
end SPR.N9.SecantPins
