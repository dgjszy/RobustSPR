import SPR.N9.Laurent.Frame

/-!
# Secants with a possibly zero constant after translation
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)


def slowDiv (M q t : ℝ) := quad M q t / t
def rapidDiv (M q t : ℝ) := quad M q t / t ^ 2

private theorem deriv (M q t : ℝ) : HasDerivAt (quad M q) (2 * (t - M)) t := by
  unfold quad
  convert (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul (2 * M))).add_const q
    using 1
  norm_num
  ring

theorem slow_deriv {M q t : ℝ} (ht : 0 < t) :
    HasDerivAt (slowDiv M q) (1 - q / t ^ 2) t := by
  convert! (deriv M q t).fun_div (hasDerivAt_id' t) ht.ne' using 1
  unfold quad
  field_simp
  ring

theorem rapid_deriv {M q t : ℝ} (ht : 0 < t) :
    HasDerivAt (rapidDiv M q) (2 * (M * t - q) / t ^ 3) t := by
  convert! (deriv M q t).fun_div ((hasDerivAt_id' t).fun_pow 2) (sq_pos_of_pos ht).ne' using 1
  unfold quad
  field_simp
  ring

variable (T : Meter)

theorem steady (h : T.fast = false) (hc : 0 < T.c) {M q : ℝ} (hn : 0 ≤ q)
    (hm : 0 < quad M q T.m) (hl : q < T.m * T.p) :
    T.Good (slowDiv M q) := by
  have h₁ := T.mh
  have h₂ := T.ph
  have h₃ := sub_pos.mpr T.mp
  have h₄ := sub_pos.mpr hl
  have hv : 0 ≤ 1 - q / T.p ^ 2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [hl,mul_lt_mul_of_pos_right T.mp h₂]
  have ht : slowDiv M q T.m ≤ slowDiv M q T.p := by
    rw [slowDiv,slowDiv,div_le_div_iff₀ h₁ h₂]
    unfold quad
    linarith only [mul_pos h₃ h₄]
  refine ⟨div_pos hm h₁,ht,_,_,slow_deriv h₁,slow_deriv h₂,hv,
    T.slow_bound h hc ?_ hv (sub_nonneg.mpr ht) ?_ ?_⟩
  · exact sub_le_sub_left (div_le_div_of_nonneg_left hn (by positivity)
      (pow_le_pow_left₀ h₁.le T.mp.le 2)) _
  all_goals
    unfold slowDiv
    field_simp
    unfold quad
    linarith only [mul_nonneg hn (sq_nonneg (T.p - T.m))]

theorem quick (h : T.fast = true) (hc : 0 < T.c) {M q : ℝ} (hn : 0 ≤ q)
    (hm : 0 < quad M q T.m) (hl : q < M * T.m) :
    T.Good (rapidDiv M q) := by
  have h₁ := T.mh
  have h₂ := T.ph
  have h₃ := sub_pos.mpr T.mp
  have h₄ := sub_pos.mpr hl
  have h₆ := pos_of_mul_pos_left (hn.trans_lt hl) h₁.le
  have h₇ := sub_pos.mpr (hl.trans (mul_lt_mul_of_pos_left T.mp h₆))
  have ha : 0 ≤ 2 * (M * T.m - q) / T.m ^ 3 := by positivity
  have hr : (T.p - T.m) * T.z * (2 * (M * T.m - q) / T.m ^ 3) ≤
      rapidDiv M q T.p - rapidDiv M q T.m := by
    unfold Meter.z rapidDiv
    field_simp
    unfold quad
    linarith only [mul_nonneg hn (sq_nonneg (T.p - T.m))]
  refine ⟨div_pos hm (sq_pos_of_pos h₁),sub_nonneg.mp
    ((mul_nonneg (mul_pos h₃ T.zp).le ha).trans hr),_,_,rapid_deriv h₁,rapid_deriv h₂,
    by positivity,T.fast_bound h hc ha ?_ hr⟩
  unfold Meter.z
  field_simp
  linarith only [mul_nonneg h₃.le hn]


end
end SPR.N9.Laurent

