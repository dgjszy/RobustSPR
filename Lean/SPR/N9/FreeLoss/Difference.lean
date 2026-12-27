import SPR.N9.FreeChord.Chart

/-!
# The changing early quotient is an affine numerator over two poles
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def shapePair (t : ℝ) := (t - C.c) * (t - C.ξ)

theorem shapePair_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.shapePair t :=
  mul_pos (sub_pos.mpr (C.cv.trans_le ht)) (sub_pos.mpr (C.ξv.trans_le ht))

theorem shapePair_lt {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    C.shapePair t < C.shapePair C.q :=
  mul_lt_mul (sub_lt_sub_right hq C.c) (sub_le_sub_right hq.le C.ξ)
    (sub_pos.mpr (C.ξv.trans_le ht)) (sub_pos.mpr (C.cv.trans C.vq)).le

theorem shapePair_eq {t : ℝ} (ht : C.v ≤ t) :
    C.upperShape t * C.shapePair t = C.shapePair t + C.rootDiff t := by
  have hh := C.shapePair_pos ht
  rw [upperShape,← show C.shapePair t = (t - C.c) * (t - C.ξ) by rfl,div_mul_cancel₀ _ hh.ne']
  unfold shapePair rootDiff
  ring

theorem diff_fifth : 0 < C.rootDiff C.v :=
  C.upper_fourth.trans (C.rising (C.ui.trans C.iv))

theorem increment_lt : C.increment < C.ξ - C.z - (C.s - C.c) := by
  unfold increment
  linarith only [C.zr]

theorem shape_cut {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    (C.upperShape C.q - C.upperShape t) * (C.shapePair t * C.shapePair C.q) <
      C.increment * (C.q - t) * (C.shapePair C.v - (t - C.v) * (C.q - C.v)) := by
  have hh := mul_pos C.diff_fifth (sub_pos.mpr (C.shapePair_lt ht hq))
  have he : (C.q - C.v) * C.shapePair t - (t - C.v) * C.shapePair C.q =
      (C.q - t) * (C.shapePair C.v - (t - C.v) * (C.q - C.v)) := by
    unfold shapePair
    ring
  linarith only [hh,congrArg (fun a => C.increment * a) he,
    congrArg (fun a => C.shapePair t * a) (C.affine C.q C.v),
    congrArg (fun a => C.shapePair C.q * a) (C.affine t C.v),
    congrArg (fun a => C.shapePair t * a) (C.shapePair_eq C.vq.le),
    congrArg (fun a => C.shapePair C.q * a) (C.shapePair_eq ht)]

theorem shape_drop {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q)
    (he : C.shapePair C.v ≤ (t - C.v) * (C.q - C.v)) :
    C.upperShape C.q < C.upperShape t := by
  have h := (C.shape_cut ht hq).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos C.increment_pos (sub_pos.mpr hq)).le
      (sub_nonpos.mpr he))
  exact sub_neg.mp (neg_of_mul_neg_left h (mul_pos (C.shapePair_pos ht)
    (C.shapePair_pos C.vq.le)).le)


end SPR.N9.FreePin.Layout
end
