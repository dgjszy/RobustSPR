import SPR.N9.Laurent.Remainder
import SPR.N9.Laurent.Shares

/-!
# The lower bound on k and positivity of the derivative multiplier
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


open Tail56 (shift pow)
open Middle (slope)

theorem rel :
    min (2 * F.A.p / (F.A.p - F.o)) F.n < (2 - F.z) / (1 - F.z) - F.w / (F.z - F.w) := by
  have hp := F.A.hm.trans F.A.mp
  have hv := F.rightSlope (F.curve false hp F.A.pl)
  have ht : 0 < F.test false F.A.p := by
    have := F.B.dp
    have := F.ew.pos _ F.A.ppos
    have := sub_pos.mpr hp
    have := sub_pos.mpr F.A.pl
    have := F.A.ppos
    simp only [test,shift,Bool.false_eq_true,if_false]
    positivity
  have hh := le_of_mul_le_mul_right (show min (2 * F.A.p / (F.A.p - F.o)) F.n*
      F.test false F.A.p ≤
      (F.A.p * (1 / (F.A.p - F.A.h) + 1 / (F.A.p - F.A.l) + slope F.E F.A.p-↑(pow false) / F.A.p))*
        F.test false F.A.p by
        exact hv.trans_eq (by ring)) ht
  have h₁ : (2 - F.z) / (1 - F.z) = 1 + F.A.p / (F.A.p - F.A.m) := by
    have := F.A.ppos
    have := sub_pos.mpr F.A.mp
    unfold z
    field_simp
    ring
  have h₂ : F.w / (F.z - F.w) = F.A.p / (F.A.l - F.A.p) := by
    have := F.A.ppos
    have := F.A.pm'
    have := F.A.lpos
    have := sub_pos.mpr F.A.pl
    unfold w z
    field_simp
  have hg := div_lt_div_of_pos_left F.A.ppos (sub_pos.mpr F.A.mp) (sub_lt_sub_left F.A.hm F.A.p)
  rw [h₁,h₂]
  rw [← neg_sub F.A.l F.A.p,div_neg] at hh
  rw [mul_sub,mul_add,mul_add,mul_one_div,mul_neg,mul_one_div,
    mul_div_cancel₀ _ F.A.ppos.ne',show (↑(pow false) : ℝ) = 3 by norm_num [Tail56.pow]] at hh
  linarith only [hh,Tail56.quartic F.ew F.A.ppos,hg]


theorem weight (hs : F.Slow) : F.bound < 2 - F.n := by
  have h₁ := F.dist₂ hs
  have hg := F.op'
  have hp := F.A.ppos
  have hl := F.A.lpos
  have hu := F.A.pm'
  have ht : F.z < F.A.m / F.o := div_lt_div_of_pos_left hu hg F.op
  have he : F.A.m / F.o * (F.A.m / F.o - 1) < 5 * F.w := by
    unfold w
    field_simp
    linarith only [h₁]
  apply Tail56.upper F.zp F.z1 F.wp F.wz ht he F.n3
  rw [show 2 * (F.A.m / F.o) / (F.A.m / F.o - F.z) = 2 * F.A.p / (F.A.p - F.o) by
    have := F.kp
    unfold z
    field_simp]
  exact F.rel

theorem positive : 0 < (F.meter F.fast).c := by
  cases h : F.fast
  · have hh := F.weight (F.slow_iff.mp h)
    have h₁ := div_pos F.wp (sub_pos.mpr F.wz)
    have h₂ := sub_pos.mpr F.z1
    change 0 < 1 + (2 - F.n) * (1 - F.z) / F.z
    unfold bound at hh
    have hh' : -F.z / (1 - F.z) < 2 - F.n := by
      rw [neg_div]
      linarith only [hh,h₁]
    rw [div_lt_iff₀ h₂] at hh'
    have hz := F.zp
    field_simp
    linarith only [hh']
  · let T := F.meter true
    rw [(T.fast_eq rfl).2.1]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (T.kpos rfl) (sub_pos.mpr T.z1).le)

theorem admissible : F.Admissible (F.meter F.fast).k := by
  unfold Admissible
  cases h : F.fast
  · change F.bound < 2 - F.n ∧ 2 - F.n ≤ 3
    exact ⟨F.weight (F.slow_iff.mp h),by linarith only [F.nn]⟩
  · change 0 ≤ 2 - (F.n - 1) ∧ 2 - (F.n - 1) ≤ 4
    exact ⟨by linarith only [F.n3],by linarith only [F.nn]⟩

end Frame

end
end SPR.N9.Laurent

