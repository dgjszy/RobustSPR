import SPR.N8.Reverse567.Ends

/-!
# The second even gap J necessarily exceeds C

The sharper prefix bound gives B(1−μ) < F when J≤C. Separate F>C
from the complementary range to retain the cost of the first contact.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

theorem wide (A : Front) (hc : A.J ≤ A.C) (hf : A.F ≤ A.C) :
    A.R * A.V * A.F < (1 + A.R) * A.C * (A.B - A.f) := by
  have hr : A.R < A.C := by linarith only [A.cr,A.pp]
  have h₁ : A.R*(A.B+A.C)*A.F ≤ (1+A.R)*A.C*(A.L+A.R) := by
    have h₂ : A.R*(1+A.F+A.R+A.C)*A.F ≤ (1+A.R)*A.C*(A.F+A.R) := by
      rcases le_total A.R A.F with hh|hh
      · have h₄ := mul_nonneg (sub_nonneg.mpr hf)
          (show 0 ≤ A.F+A.R+A.R^2 by linarith only [A.fp,A.rp,sq_nonneg A.R])
        linarith only [h₄,mul_pos (sq_pos_of_pos A.fp)
          (sub_pos.mpr (hh.trans_lt A.F1))]
      · have h₄ := mul_pos (sub_pos.mpr hr)
          (show 0 < A.F+A.R+A.R^2 by linarith only [A.fp,A.rp,sq_nonneg A.R])
        linarith only [h₄,mul_nonneg A.rp.le (mul_nonneg A.rp.le (sub_nonneg.mpr hh)),
          mul_nonneg A.rp.le (sub_nonneg.mpr hh),mul_pos (mul_pos A.rp A.fp)
            (sub_pos.mpr A.F1)]
    rw [A.br,A.sr]
    have h₃ : A.R*A.F < (1+A.R)*A.C := by
      linarith only [hr,A.cp,mul_pos A.rp (sub_pos.mpr A.F1),mul_pos A.rp A.cp]
    linarith only [h₂,mul_pos (sub_pos.mpr h₃) (sub_pos.mpr A.fl)]
  have h₄ : A.L+A.R < A.B-A.f := by linarith only [A.f1,A.br,A.sr]
  have hv : A.V ≤ A.B+A.C := by linarith only [hc,A.vr]
  linarith only [h₁,mul_le_mul_of_nonneg_right hv (mul_pos A.rp A.fp).le,
    mul_lt_mul_of_pos_left h₄ (mul_pos (add_pos zero_lt_one A.rp) A.cp)]

theorem tight (A : Front) (hf : A.C < A.F) :
    A.R * A.V * A.F < (1 + A.R) * A.J * (A.B - A.f) := by
  have hr : A.R < A.F := by linarith only [A.cr,A.pp,hf]
  have h₁ : A.F^2 < A.J*(1-A.f) := by
    linarith only [A.cap,mul_lt_mul_of_pos_left A.fl A.fpos,
      mul_lt_mul_of_pos_right A.ff A.fp]
  have h₂ : A.J*A.F < A.J-A.F^2 := by
    linarith only [h₁,mul_lt_mul_of_pos_left A.ff A.jp]
  have h₃ : A.F < A.B-1 := by linarith only [A.br,A.sr,A.rp,A.fl]
  have h₄ : A.F^2*A.V < A.J*(A.B-A.f) := by
    rw [A.vr]
    linarith only [h₁,mul_lt_mul_of_pos_right h₂ (A.fp.trans h₃),
      mul_lt_mul_of_pos_left h₃ (mul_pos A.jp A.fp)]
  have h₅ : 0 < A.B-A.f := by linarith only [A.f1,A.br,A.sr,A.rp,A.lp]
  linarith only [h₄,mul_lt_mul_of_pos_right hr (mul_pos A.vp A.fp),
    mul_pos A.rp (mul_pos A.jp h₅)]

include H

theorem Valid.jc : A.C < A.J := by
  by_contra! hc
  have hz := H.right hc
  rcases le_or_gt A.F A.C with hf|hf
  · have hb : A.B*(1-A.μ) < A.J+A.F-A.C := by
      have hs : A.B < A.K+A.F := by linarith only [H.sum,A.kr,A.bc]
      have hm := H.second hf
      rw [A.kr] at hs hm
      rw [A.bc] at hs hm ⊢
      linarith only [hm,mul_lt_mul_of_pos_left hs (sub_pos.mpr A.mu)]
    have he : A.C*(A.B*(1-A.μ)) < A.J*A.F := by
      linarith only [mul_lt_mul_of_pos_left hb A.cp,
        mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hf)]
    linarith only [mul_lt_mul_of_pos_right (wide A hc hf) A.jp,
      mul_lt_mul_of_pos_right hz A.cp,mul_lt_mul_of_pos_left he (mul_pos A.rp A.vp)]
  · have he : A.B*(1-A.μ) < A.F := by
      have hh := H.first
      rw [A.kr] at hh
      rw [A.bc] at hh ⊢
      linarith only [hh,mul_le_mul_of_nonneg_left hc A.mp.le]
    linarith only [tight A hf,hz,mul_lt_mul_of_pos_left he (mul_pos A.rp A.vp)]

end Front

end
end SPR.N8.Reverse567
