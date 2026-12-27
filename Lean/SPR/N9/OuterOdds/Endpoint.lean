import SPR.N9.Pole44.Values
import SPR.N9.Origin115.Odd

/-!
# An outer bound from the same odd width

The lower quartic is nonpositive at the fourth contact and between its
last two roots. It is strictly positive at the last high even root.
The shifted width may be constant. Its two leading coefficients need
not be positive.
-/
noncomputable section
namespace SPR.N9.OuterOdds

open Pole44

variable (C : Pole44.Chart)

/-- Both late factors are retained, also for the reciprocal chart. -/
theorem compare_at {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ C.δ)
    (he : (C.J false).eval t ≤ 0) :
    t * (t - C.η) * (C.β - t) * (C.ν - t) <
      C.δ * (C.δ - C.η) * (C.δ - C.β) * (C.δ - C.ν) := by
  have hi := C.ξπ.trans (C.πi.trans C.iu)
  have hu := C.uv.trans (C.vd.trans (C.dx.trans (C.xβ.trans
    (C.βk.trans (C.kγ.trans (C.γν.trans (C.νN.trans C.Nδ)))))))
  have hξ := hi.trans hu
  have hd : 0 < (C.J false).eval C.δ := by
    rw [C.evalJ0]
    exact mul_pos (C.lp _ _) (mul_pos (mul_pos (mul_pos
      (sub_pos.mpr (C.wε.trans (C.wξ.trans hξ))) (sub_pos.mpr hξ))
      (sub_pos.mpr hu)) (sub_pos.mpr C.Nδ))
  have hw : C.W.eval t ≤ C.W.eval C.δ := (C.width false).mono ht hh
  rw [C.evalW, C.evalW] at hw
  have hq : (C.J true).eval t < (C.J true).eval C.δ := by
    linarith only [he,hd,hw]
  rw [C.evalJ1, C.evalJ1] at hq
  rw [← neg_sub t C.ν, ← neg_sub t C.β, mul_neg, mul_neg, neg_mul, neg_neg]
  exact (mul_lt_mul_iff_right₀ (C.lp false true)).mp hq

/-- Fourth contact versus the last high even root, measured from the first contact. -/
theorem fourth :
    (C.w - C.τ) * (C.w - C.η) * (C.β - C.w) * (C.ν - C.w) <
      (C.δ - C.τ) * (C.δ - C.η) * (C.δ - C.β) * (C.δ - C.ν) := by
  have hw := C.τp.trans C.τw
  have hd := C.wN.trans C.Nδ
  have he : (C.J false).eval C.w < 0 := by
    rw [C.evalJ0]
    exact mul_neg_of_pos_of_neg (C.lp _ _) (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr C.wε)
      (sub_neg.mpr C.wξ)) (sub_neg.mpr C.wu)) (sub_neg.mpr C.wN))
  have hf := sub_pos.mpr (C.ηb.trans (C.bc.trans C.cw))
  have hp := mul_pos (mul_pos hf (sub_pos.mpr C.wβ)) (sub_pos.mpr C.wν)
  have ht := compare_at C hw.le hd.le he.le
  simp only [mul_assoc] at ht ⊢
  have hs := mul_lt_mul_of_pos_left ht (sub_pos.mpr (C.τw.trans hd))
  have hm := mul_pos (sub_pos.mpr hd) C.τp
  apply (mul_lt_mul_iff_right₀ (hw.trans hd)).mp
  linarith only [hs, mul_pos hm hp]

/-- No root separation beyond the original interlacing is needed. -/
theorem middle {t : ℝ} (ht : C.u ≤ t) (hk : t ≤ C.N) :
    t * (t - C.η) * (C.β - t) * (C.ν - t) <
      C.δ * (C.δ - C.η) * (C.δ - C.β) * (C.δ - C.ν) := by
  have hw := C.wu.trans_le ht
  apply compare_at C ((C.τp.trans C.τw).trans hw).le (hk.trans C.Nδ.le)
  rw [C.evalJ0]
  exact mul_nonpos_of_nonneg_of_nonpos (C.lp _ _).le (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_pos (sub_pos.mpr (C.wε.trans hw))
      (sub_pos.mpr ((C.ξπ.trans (C.πi.trans C.iu)).trans_le ht))).le
      (sub_nonneg.mpr ht)) (sub_nonpos.mpr hk))

end SPR.N9.OuterOdds
end
