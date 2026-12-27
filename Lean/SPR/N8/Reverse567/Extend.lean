import SPR.N8.Reverse567.Long

/-!
# Closing the long case below the line t=3e
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

include H

theorem Valid.extend {t b : ℝ} (ht : A.t ≤ t) (hb : A.B ≤ b) :
    b * A.μ * (t + A.D * A.μ) < (t - A.θ) * (b - 2 * A.μ) := by
  have hp := sub_pos.mpr (lt_of_lt_of_le (H.positive H.fc) ht)
  have h₁ : A.B*A.μ*(t+A.D*A.μ) < (t-A.θ)*(A.B-2*A.μ) := by
    linarith only [H.gain,mul_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr H.limit).le]
  have h₂ : 0 < t-A.θ-A.μ*(t+A.D*A.μ) := by
    apply pos_of_mul_pos_right _ A.bp.le
    linarith only [h₁,mul_pos A.mp hp]
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr hb) h₂.le]

theorem Valid.compare {t b m n : ℝ} (ht : A.t ≤ t) (hb : A.B ≤ b)
    (hm : 0 < m) (hn : 0 < n) (ha : m < A.μ * n) :
    (b * n - 2 * m) * (A.P - t * A.R) * n + m * (t * n + A.D * m) * b * A.R < 0 := by
  have h₁ := H.extend ht hb
  have hp := sub_pos.mpr (lt_of_lt_of_le (H.positive H.fc) ht)
  have hd := H.dp
  have hμ := A.mp
  have ht' := H.tpos.trans_le ht
  have hb' := A.bp.trans_le hb
  have hl : b*m*(t*n+A.D*m) < b*(A.μ*n)*(t*n+A.D*(A.μ*n)) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ha hb')
      (show 0 < t*n+A.D*m by positivity))
    gcongr
  have hr : (t-A.θ)*(b-2*A.μ)*n^2 < (t-A.θ)*(b*n-2*m)*n := by
    linarith only [mul_lt_mul_of_pos_left ha (mul_pos hp hn)]
  have he : b*m*(t*n+A.D*m) < (t-A.θ)*(b*n-2*m)*n := by
    linarith only [hl,hr,mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hn)]
  have hq := congrArg (fun x => x*(b*n-2*m)*n) A.θr
  dsimp only at hq
  linarith only [mul_lt_mul_of_pos_right he A.rp,hq]

/-- The polynomial is checked on the closed boundary D=0 as well. -/
theorem Valid.above : 3 * A.e < A.t := by
  by_contra! ht
  have hb : A.B ≤ 2+3*A.e+A.D := by linarith only [A.bd,ht]
  have he : A.e < 1 := by linarith only [A.er,A.pp]
  have hd := H.dp
  have hep := A.ep
  have hp := A.pp
  have hm : 0 < 4*A.e*(1+A.D)*(2+A.D-A.e) := by
    have ht' : 0 < 2+A.D-A.e := by linarith only [he,hd]
    positivity
  have hn : 0 < A.P*(2+3*A.e+A.D)*(2+A.D+1) := by positivity
  have ha : 4*A.e*(1+A.D)*(2+A.D-A.e) < A.μ*(A.P*(2+3*A.e+A.D)*(2+A.D+1)) := by
    have hh : 1+A.D = A.C := by unfold D; ring
    rw [hh]
    linarith only [H.floor,mul_le_mul_of_nonneg_left hb
      (mul_pos (mul_pos A.mp hp) (show 0 < 3+A.D by positivity)).le]
  have hx := H.compare ht hb hm hn ha
  have hy := signLongLow hep he hd
  dsimp only [longLow] at hy
  rw [← A.rd,show 1-A.e = A.P by linarith only [A.er]] at hy
  exact hx.not_ge hy

end Front

end
end SPR.N8.Reverse567
