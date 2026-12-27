import SPR.N9.SingleWindow.Burden
import SPR.N9.SingleChord.Ceiling

/-!
# Use ordinary odd width once on the whole open interval
-/
noncomputable section
namespace SPR.N9.SingleWindow
open Twelve SPR.N8
variable (C : Pole44.Chart) (hs : C.row = 6) (L : Twin.Pair)

theorem charge {t : ℝ} (ht : C.w < t) :
    (C.capture hs L).g * pot (C.capture hs L) C.w * (C.w - C.η) <
      C.cost false * C.W.eval t := by
  have hj : (C.J false).eval C.w < 0 := by
    rw [C.evalJ0]
    exact mul_neg_of_pos_of_neg (C.lp _ _)
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr C.wε) (sub_neg.mpr C.wξ))
        (sub_neg.mpr C.wu)) (sub_neg.mpr C.wN))
  have hv : C.W.eval C.w ≤ C.W.eval t := (C.width false).mono
    (C.τp.trans C.τw).le ht.le
  have hg : (C.J true).eval C.w < C.W.eval t :=
    lt_of_lt_of_le (by rw [C.evalW]; linarith only [hj]) hv
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hg (C.cp false))
  rw [C.evalJ1]
  change C.cost false * C.lead false true * (C.w * (C.β - C.w) * (C.ν - C.w)) * (C.w - C.η) = _
  ring

theorem weak {t : ℝ} (ht : C.s < t) (hi : t < C.i) :
    let D := C.capture hs L
    burden D t + D.g * (C.w - C.η) * pot D C.w / pot D t < D.g * (t - C.η) := by
  let D := C.capture hs L
  have hw := C.ws.trans ht
  have hp := C.τp.trans (C.τw.trans hw)
  have hc := C.cw.trans hw
  have hd := hi.trans (C.iu.trans (C.uv.trans C.vd))
  have hb := hd.trans (C.dx.trans C.xβ)
  have hj := hb.trans (C.βh.trans C.hj)
  have hn := hb.trans (C.βh.trans C.hν)
  have ha : 0 < base D t :=
    mul_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd)) (sub_pos.mpr hj)
  have hq := pot_pos D hp hb hn
  have he := (C.sheet false false).nonneg t hp.le
  change 0 ≤ (C.S false false).eval t at he
  rw [C.opposite,C.lowerChart hs L,← mul_add] at he
  have hr := nonneg_of_mul_nonneg_right he (C.sp _)
  have hk : TailPeak.core C.fiveLayout t = -base D t := by
    change (C.c - t) * (C.d - t) * (C.j - t) = -((t - C.c) * (C.d - t) * (C.j - t))
    ring
  rw [identity D hp hc hd.ne' hj hb hn,hk] at hr
  have hz : C.cost false * C.W.eval t ≤ pot D t * (D.g * (t - C.η) - burden D t) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    change 0 ≤ base D t * pot D t * (D.g * (t - C.η) - burden D t)+_ at hr
    linarith only [hr]
  have hx : D.g * pot D C.w * (C.w - C.η) < pot D t * (D.g * (t - C.η) - burden D t) :=
    (charge C hs L hw).trans_le hz
  change burden D t + D.g * (C.w - C.η) * pot D C.w / pot D t < D.g * (t - C.η)
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hq]
  linarith only [hx]

end SPR.N9.SingleWindow
end
