import SPR.N9.DoubleFour.Source

/-!
# The logarithmic version of the fourth-cell endpoint bound
-/

namespace SPR.N9.DoubleFour

noncomputable section


open Ratio SPR.N8 SPR.N8.Horizontal

variable {p q t : ℝ}

private theorem log_dist (ht : t < p) (hp : p < q) :
    Real.log (Chord.dist p q t) = step p q t := by
  rw [Chord.dist,Real.log_div (abs_pos.mpr (sub_pos.mpr (ht.trans hp)).ne').ne'
    (abs_pos.mpr (sub_pos.mpr ht).ne').ne',Real.log_abs,Real.log_abs]
  rfl

theorem endpoint (A : Layout) (hu : A.u < p) (hp : p < q) (hw : q < A.w)
    (he : step p q 0 + step p q A.α + step p q A.c + step p q A.u <
      2 * step p q A.a + 2 * step p q A.b) : Fourth.EndBound A := by
  apply Fourth.endpoint A hu hp hw
  have h₁ := A.up.trans hu
  have h₂ := A.αc.trans (A.cu.trans hu)
  have h₃ := A.cu.trans hu
  have h₄ := A.aα.trans h₂
  have h₅ := A.bc.trans h₃
  have hm := Middle.dist_pos h₁ hp
  have hn := Middle.dist_pos h₂ hp
  have ho := Middle.dist_pos h₃ hp
  have ht := Middle.dist_pos hu hp
  have ha := Middle.dist_pos h₄ hp
  have hb := Middle.dist_pos h₅ hp
  rw [← Real.log_lt_log_iff (mul_pos (mul_pos (mul_pos hm hn) ho) ht)
      (mul_pos (pow_pos ha 2) (pow_pos hb 2)),
    Real.log_mul (mul_pos (mul_pos hm hn) ho).ne' ht.ne',
    Real.log_mul (mul_pos hm hn).ne' ho.ne',Real.log_mul hm.ne' hn.ne',
    Real.log_mul (pow_pos ha 2).ne' (pow_pos hb 2).ne',Real.log_pow,Real.log_pow,
    log_dist h₁ hp,log_dist h₂ hp,log_dist h₃ hp,log_dist hu hp,log_dist h₄ hp,log_dist h₅ hp]
  simpa only [Nat.cast_ofNat] using he

theorem right_step (p q t : ℝ) : changeLog (t-p) (t-q) = step p q t := by
  rw [step,← neg_sub t p,← neg_sub t q,change_neg]

theorem log_div {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    changeLog (a/c) (b/d) = changeLog a b - changeLog c d := by
  unfold changeLog
  rw [Real.log_div ha.ne' hc.ne',Real.log_div hb.ne' hd.ne']
  ring

end
end SPR.N9.DoubleFour

