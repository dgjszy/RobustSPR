import SPR.N9.Descent.Cross

/-!
# The first row bounds the centre without a projective change of scale
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace FrameBound

variable (F : Frame) {Q f : ℝ}

theorem rp' : 0 < R F := div_pos (rp F) F.bp
theorem pp : 0 < P F := mul_pos F.S.gain F.S.L.sp
theorem r_eq : R F * F.b = F.r := div_mul_cancel₀ _ F.bp.ne'
theorem ab' : 0 < 1 - P F * F.b :=
  sub_pos.mpr ((pa F).trans F.S.L.small)

theorem factor :
    (F.r - F.a) * (F.a - P F * F.b) < (R F - P F) * F.a * (F.η - F.a) := by
  have h₁ : F.r - F.a < R F * (F.η - F.a) := by
    have he := F.br.trans F.re
    linarith only [r_eq F,mul_pos (rp' F) (sub_pos.mpr he),
      mul_pos (sub_pos.mpr (Ru F)) F.ap]
  have h₂ : R F * (F.a - P F * F.b) < (R F - P F) * F.a := by
    linarith only [congrArg (fun t ↦ t * P F) (r_eq F),
      mul_pos (pp F) (sub_pos.mpr F.ar)]
  have h₃ := sub_pos.mpr ((pa F).trans F.aa)
  have h₄ := sub_pos.mpr (F.ab.trans (F.br.trans F.re))
  linarith only [mul_lt_mul_of_pos_right h₁ h₃,mul_lt_mul_of_pos_right h₂ h₄]

theorem direct (h : F.Reads Q) (hq : 1 - F.α < Q) :
    (1 - P F * F.b) * (F.c - F.a) < (R F - P F) * (F.s - F.a) := by
  have h₁ := h.a
  have ha := sub_pos.mpr F.aa
  have hs := sub_pos.mpr (F.ab.trans (F.bu.trans F.us))
  have hm := mul_pos F.ap (sub_pos.mpr (F.ab.trans (F.br.trans F.re)))
  rw [Frame.A,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ha] at h₁
  have h₂ : (1 - P F * F.b) * (F.a - F.α) ≤ (F.a - P F * F.b) * Q := by
    linarith only [mul_pos (sub_pos.mpr (F.ab.trans F.bi)) (sub_pos.mpr (pa F)),
      mul_pos (sub_pos.mpr ((pa F).trans F.aa)) (sub_pos.mpr hq)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos (sub_pos.mpr F.ar) hs).le
  have h₄ := mul_le_mul_of_nonneg_left h₁ (ab' F).le
  have h₅ := mul_lt_mul_of_pos_right (factor F) (mul_pos hs h.pos)
  apply lt_of_mul_lt_mul_left _ (mul_pos h.pos hm).le
  linarith only [h₃,h₄,h₅]

theorem first (h : F.Reads Q) (hq : 1 - F.α < Q) :
    (1 - P F * F.b) * (F.c - F.r) < (R F - P F) * (F.s - F.r) := by
  have he : (F.c - F.r) * (F.s - F.a) < (F.c - F.a) * (F.s - F.r) := by
    linarith only [mul_pos (sub_pos.mpr F.ar) (sub_pos.mpr (cs F))]
  have ha := sub_pos.mpr (F.ab.trans (F.bu.trans F.us))
  have hs := sub_pos.mpr (F.rb.trans (F.bu.trans F.us))
  have hl := mul_lt_mul_of_pos_left he (ab' F)
  apply lt_of_mul_lt_mul_right _ ha.le
  linarith only [hl,mul_lt_mul_of_pos_right (direct F h hq) hs]

end FrameBound
end
end SPR.N9.Descent

