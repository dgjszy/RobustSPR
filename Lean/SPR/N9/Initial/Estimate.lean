import SPR.N9.Initial.Residual

/-!
# Two strict bounds on one positive residual increment
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial Bands Ratio
open SPR.N9.Spur (Source)

variable (B : Source true) (b : Shift.Pin B.D 2 true)

open SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout)

variable {L : Pair} {δ : ℝ}


theorem logS (hm : L.m < 0) {t : ℝ} (ht : B.τ < t) (hx : t < B.x) :
    Real.log (B.layout.S L (t - B.ε)) = 2 * (Real.log (t - B.τ) + Real.log (t - B.x)+
      Real.log (t - B.y)) + Real.log (L.val (t - B.ε)) := by
  have hl := (Head11.inc hm (sub_pos.mpr B.et)
    (sub_lt_sub_right ht B.ε)).2
  have hp := (L.nn (sub_pos.mpr B.et).le).trans_lt hl
  have he := mul_ne_zero (sub_neg.mpr hx).ne (sub_neg.mpr (hx.trans B.xy)).ne
  simp only [Layout.S,Layout.V,Layout.R,Source.layout,sub_sub_sub_cancel_right]
  rw [Real.log_mul (pow_ne_zero _ he) (mul_pos (sq_pos_of_pos (sub_pos.mpr ht)) hp).ne',
    Real.log_mul (sq_pos_of_pos (sub_pos.mpr ht)).ne' hp.ne',
    Real.log_pow,Real.log_pow,Real.log_mul (sub_neg.mpr hx).ne (sub_neg.mpr (hx.trans B.xy)).ne]
  push_cast
  ring

def inc (B : Source true) (b : Shift.Pin B.D 2 true) (L : Pair) :=
  changeLog (L.val (B.a - B.ε)) (L.val (b.t - B.ε))

theorem expand (hm : L.m < 0) (hd : 0 < δ) (ha : Read B L δ B.a) (hb : Read B L δ b.t) :
    2 * (step B.a b.t B.τ + step B.a b.t B.x + step B.a b.t B.y) + inc B b L =
      growth B.a b.t (B.D.P true) + growth B.a b.t (B.D.W true) := by
  rw [← base B b hd ha hb,changeLog,logS B hm (a₀ B) ((ab B b).trans (bx B b)),
    logS B hm ((a₀ B).trans (ab B b)) (bx B b)]
  unfold inc step changeLog
  ring

theorem raw (hm : L.m < 0) (hd : 0 < δ) (ha : Read B L δ B.a) (hb : Read B L δ b.t) :
    step B.a b.t B.τ + step B.a b.t B.y + inc B b L < step B.a b.t B.ε ∧
    inc B b L < step B.a b.t B.ε + step B.a b.t (B.D.z true false 1) := by
  have hi := step_right (ab B b) (bi B b) ((iv B).trans (B.vd.trans B.dx))
  have hh := step_right (ab B b) (bd B b) B.dx
  have he := expand B b hm hd ha hb
  constructor <;> linarith only [he,hi,hh,Xg B b,Eg B b,Wg B b]

end
end SPR.N9.Initial

