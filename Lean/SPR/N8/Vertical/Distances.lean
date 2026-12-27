import SPR.N8.Vertical.Round
import SPR.N8.Vertical.Complex

/-!
# Factoring the four squared distances and the two circle averages
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Sheets Twin
open Horizontal (chi Image)

namespace Round

variable {b c d s : ℝ} {t : ℂ} (r : Round c d s b t)

include r

theorem linear_sq {x : ℝ} (hd : x ≠ d) :
    (b ^ 2 + s ^ 2)*‖aeval t (Sheets.linear x)‖^2 =
      (x - d) ^ 2 * (b ^ 2 + (s * chi c d x) ^ 2) := by
  rw [linear_norm,r.law,chi]
  have := sub_ne_zero.mpr hd
  field_simp

theorem small (hc : 0 < c) (hcd : c < d) (hb : 0 < b) : ‖t‖ ≤ d := by
  apply le_of_sq_le_sq _ (hc.trans hcd).le
  apply le_of_mul_le_mul_left _ (show 0 < b^2+s^2 by positivity)
  have hh := r.law 0
  simp only [Complex.ofReal_zero,zero_sub,norm_neg,even_two.neg_pow] at hh
  linarith only [hh,mul_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ hc.le hcd.le 2)) (sq_nonneg s)]

theorem qbound {A : Pair} {m e : ℝ} (ha : 0 ≤ A.m) (hp : Image A c d m e) :
    (b ^ 2 + s ^ 2)*‖aeval t (quadC A)‖ ≤ A.val d * (b ^ 2 + (s * e) ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (pair_norm ha t) (by positivity)).trans ?_
  rw [mul_add,r.law,mul_pow s e]
  have h := hp.sq
  unfold Pair.val Twin.quad at h ⊢
  linarith only [congrArg (fun x => x*s^2) h]

theorem both (hb : 0 < b) (hs : 0 < s) :
    (b ^ 2 + s ^ 2) * (‖aeval t (Sheets.linear c)‖*‖aeval t (Sheets.linear d)‖) =
      (d - c) ^ 2 * b * s := by
  rw [linear_norm,linear_norm,← sq_eq_sq₀ (by positivity) (by positivity)]
  have he := congrArg₂ (· * ·) (r.law c) (r.law d)
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero,zero_add] at he
  linarith only [he]

end Round

end
end SPR.N8.Vertical
