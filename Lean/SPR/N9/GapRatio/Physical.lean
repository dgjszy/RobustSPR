import SPR.N9.GapRatio.Read
import SPR.N9.GapRatio.Transform
import SPR.N9.FreePin.Layout

/-!
# A necessary quadratic sign on the original pair of contacts

The orientation is the one chosen by FreePin, including its actual reciprocal
chart. No claim about equality of the leading coefficients of true blocks is used.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift Terminal Terminal.Frame GapRatio
variable (C : Layout)

theorem left_s : C.c < C.s ∧ C.ξ < C.s :=
  ⟨sub_lt_sub_right (C.ok.mono 3 4 (by decide) (by decide) (by decide)) _,
    sub_lt_sub_right (C.ok.after false false 1 4 (by decide) (by decide)
      (by decide) (by decide)) _⟩

theorem read_lower {t : ℝ} (hst : C.s < t) (htd : t < C.d)
    (he : (C.sheet false false).eval t = 0) :
    core C.s C.c C.ξ C.h C.Y C.d t * extra C.r C.α C.l C.j C.O C.N t * (t - C.i) =
      C.lo * C.lead false false / (C.hi * C.lead true false) * (t - C.K) := by
  have hf : (C.F false).eval t =
      C.lead true false * ((t - C.α) * (t - C.i) * (t - C.Y) * (t - C.O)) := by
    rw [F, taylor_eval, C.ok.edge_eval]
    unfold α i Y O lead
    ring
  have heq : C.Vw.eval t * (C.H false).eval t + C.Xw.eval t * (C.F false).eval t = 0 := by
    simpa only [sheet, Vw, H, Xw, F, taylor_eval, Data.Q, eval_add, eval_mul] using he
  rw [C.toFrame.low, C.Hplus, C.toFrame.high, hf] at heq
  have htj := htd.trans C.dj
  exact GapRatio.scale C.hp (C.lead_pos true false)
    ((C.origin.trans (C.ωα.trans (C.αρ.trans (C.ρc.trans C.left_s.1)))).trans hst)
    (C.left_s.1.trans hst) (C.left_s.2.trans hst) htd htj
    (htj.trans (C.jp.trans C.pN)) heq

/-- Dropping the increasing factors still leaves a strict fall. -/
theorem lower_drop :
    core C.s C.c C.ξ C.h C.Y C.d C.v < core C.s C.c C.ξ C.h C.Y C.d C.u := by
  have huv := C.ui.trans (C.iK.trans C.Kv)
  have hr := C.origin.trans C.ωr
  have hu := C.ra.trans (C.aρ.trans (C.ρc.trans (C.left_s.1.trans C.su)))
  have ha := C.αz.trans (C.zr.trans hu)
  have hj := C.vd.trans C.dj
  have hl := C.jp.trans (C.pN.trans (C.Nδ.trans (C.δq.trans C.ql)))
  have hn := hj.trans (C.jp.trans C.pN)
  have ho := C.Nδ.trans C.δO
  refine eliminate C.ui C.iK C.Kv
    (extra_pos hr hu ha (huv.trans hj) hl (huv.trans hn) ho)
    (extra_lt hr hu ha huv hj hl hn ho)
    (div_pos (mul_pos C.lop (C.lead_pos false false))
      (mul_pos C.hp (C.lead_pos true false)))
    (C.read_lower C.su (huv.trans C.vd) ?_) (C.read_lower (C.su.trans huv) C.vd ?_)
  · rw [sheet, taylor_eval, u, sub_add_cancel]
    exact C.four.zero _ _ (by decide) (by decide)
  · rw [sheet, taylor_eval, v, sub_add_cancel]
    exact C.fourH.zero _ _ (by decide) (by decide)

/-- Eliminate the earlier contact while retaining both true lower roots. -/
theorem gap_escape :
    escape (rel C.s C.v C.c) (rel C.s C.v C.ξ) (rel C.s C.v C.d)
      (rel C.s C.v C.h) (rel C.s C.v C.Y) :=
  necessary C.left_s.1 C.left_s.2 C.su (C.ui.trans (C.iK.trans C.Kv)) C.vd
    (C.dx.trans (C.xk.trans C.kh)) (C.dx.trans (C.xk.trans C.kY)) C.lower_drop

theorem gap_either :
    (C.s - C.c) * (C.s - C.ξ) < (C.v - C.s) * (C.i - C.s) ∨
    (C.h - C.d) * (C.Y - C.d) < (C.d - C.v) * (C.d - C.s) := by
  have huv := C.ui.trans (C.iK.trans C.Kv)
  refine (either_side C.left_s.1 C.left_s.2 C.su huv C.vd (C.dx.trans (C.xk.trans C.kh))
    (C.dx.trans (C.xk.trans C.kY)) C.lower_drop).imp
      (fun hh => hh.trans ?_) (fun hh => hh.trans ?_)
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_right C.ui _) (sub_pos.mpr (C.su.trans huv))
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_left C.su _) (sub_pos.mpr C.vd)

end
end SPR.N9.FreePin.Layout
