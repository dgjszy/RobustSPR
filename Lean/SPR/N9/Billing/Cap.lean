import SPR.N9.Billing.Loss

/-!
# Three estimates for the lost gain using one negative-axis probe
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def r := max 0 (S.V - S.F)
def T := S.δ * S.r / S.z
def x := Real.sqrt S.m
def root := Real.sqrt (S.K * S.H)
def c := 2 * S.m / (1 + 2 * S.x)

theorem rn : 0 ≤ S.r := le_max_left _ _
theorem small : S.V - S.r ≤ S.F := sub_le_comm.mp (le_max_right 0 (S.V - S.F))
theorem smallV : S.V - S.r ≤ S.V := sub_le_self _ S.rn
theorem Tn : 0 ≤ S.T := div_nonneg (mul_nonneg S.δp.le S.rn) S.zp.le
theorem Tr : S.T ≤ S.r := (div_le_iff₀ S.zp).mpr (by
  rw [mul_comm S.r]; exact mul_le_mul_of_nonneg_right S.δz.le S.rn)
theorem δr : S.δ * S.r ≤ S.T := by
  have hz : S.z ≤ 1 := sub_le_self _ (mul_pos S.Bp S.Vp).le
  exact le_div_iff₀ S.zp |>.mpr (mul_le_of_le_one_right (mul_nonneg S.δp.le S.rn) hz)
theorem xp : 0 < S.x := Real.sqrt_pos.mpr S.mp
theorem xm : S.x ^ 2 = S.m := Real.sq_sqrt S.mp.le
theorem x1 : S.x < 1 := by
  apply lt_of_pow_lt_pow_left₀ 2 one_pos.le
  rw [S.xm,one_pow]
  exact S.m1
theorem root_pos : 0 < S.root := Real.sqrt_pos.mpr (mul_pos S.Kp S.Hp)
theorem square : S.root ^ 2 = S.K * S.H := Real.sq_sqrt (mul_pos S.Kp S.Hp).le
theorem root_V : S.root < S.V := by
  apply lt_of_pow_lt_pow_left₀ 2 S.Vp.le
  rw [S.square,sq]
  exact mul_lt_mul S.KV S.HV.le S.Hp S.Vp.le
theorem twice_root : 2 * S.root ≤ S.K + S.H := by
  apply le_of_sq_le_sq _ (add_pos S.Kp S.Hp).le
  linarith only [S.square,sq_nonneg (S.K - S.H)]
theorem cp_pos : 0 < S.c := div_pos (mul_pos (by norm_num) S.mp)
  (add_pos one_pos (mul_pos (by norm_num) S.xp))
theorem v_z : 1 - S.t * S.V < S.z := sub_lt_sub_left (mul_lt_mul_of_pos_right S.Bt S.Vp) _
theorem v_1 : 1 - S.t * S.V < 1 := sub_lt_self _ (mul_pos S.tp S.Vp)
theorem under {y : ℝ} (hr : 0 < S.r)
    (h : (S.V - S.F) * (1 + S.t * S.n) ≤ (1 - S.t * S.V) * y) :
    S.r < (1 - S.t * S.V) * y := by
  have he : S.r = S.V - S.F := max_eq_right (by
    rcases le_total (S.V - S.F) 0 with h|h
    · exact False.elim (hr.not_ge (max_le le_rfl h))
    exact h)
  rw [← he] at h
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right hr (lt_add_of_pos_right _ (mul_pos S.tp S.np))) h

theorem first_loss (hr : 0 < S.r) :
    S.r < S.z * (S.p * (1 - S.m) - S.n) := by
  have h₁ := S.under hr S.gain₁
  have h₂ := good S.tp.le S.t1 (S.KV.trans S.V1).le
  have h₃ : 0 < S.K + S.H - S.t * S.K * S.H := by
    linarith only [mul_pos h₂ S.Hp,S.Kp]
  have h₄ := mul_pos S.mp h₃
  have he : S.r < (1 - S.t * S.V) * (S.p * (1 - S.m) - S.n) := by
    linarith only [h₁,mul_pos S.vgood h₄]
  exact he.trans (mul_lt_mul_of_pos_right S.v_z (pos_of_mul_pos_right (hr.trans he) S.vgood.le))

end Site

end
end SPR.N9.Billing

