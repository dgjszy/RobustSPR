import SPR.N9.Billing.Derivative

/-!
# Actual relative slope and a general bound at the second mark
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open SPR.N8.Fourth (Rate)
open Filter Topology

def cap := hat S.B S.K + hat S.B S.H

theorem cap_pos : 0 < S.cap := add_pos
  (div_pos S.Kp (good S.Bp.le S.B1 (S.KV.trans S.V1).le))
  (div_pos S.Hp (good S.Bp.le S.B1 (S.HV.trans S.V1).le))

theorem rate_cap : S.rate S.B ≤ S.high S.B * S.cap := by
  rw [rate,high,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have aux {x y : ℝ} (h : x ≤ y) (hy : y < S.V) : hat S.B x ≤ hat S.B y := by
    rcases h.eq_or_lt with rfl|h'
    · exact le_rfl
    exact (hat_mono S.Bp.le S.B1 h' (hy.trans S.V1).le).le
  have h₁ := good S.Bp.le S.B1 ((S.σV i).trans S.V1).le
  have h₂ := good S.Bp.le S.B1 ((S.τV i).trans S.V1).le
  exact mul_le_mul_of_nonneg_left (add_le_add (aux (S.σK i) S.KV) (aux (S.τH i) S.HV))
    (div_pos (S.weight_pos i) (mul_pos h₁ h₂)).le

theorem upos : 0 < 1 + S.B * S.p := add_pos one_pos (mul_pos S.Bp S.pp)
theorem gb_lower : -S.cap < S.g S.B := by
  rw [g,lt_div_iff₀ (S.total_pos S.Bp.le S.B1),total]
  have h₁ := div_pos S.mp S.upos
  have h₂ := div_pos S.pp S.upos
  linarith only [S.rate_cap,mul_pos h₁ h₂,mul_pos h₁ S.cap_pos]

theorem actual {y : ℝ} (ha : S.a ≤ y) (hy : y < S.L.u) :
    Rate y S.G (-S.g (y - S.a)) := by
  have hu : y - S.a < 1 := (sub_lt_sub_right hy S.a).trans_eq S.ueq
  have hr := S.L.ra.trans_le ha
  have hk := hy.trans (S.L.uv.trans S.L.vk)
  have h₁ := S.total_rate (sub_nonneg.mpr ha) hu
  unfold Rate at h₁ ⊢
  have h₂ := (h₁.comp y ((hasDerivAt_id' y).sub_const S.a)).const_mul S.g₀
  rw [mul_one,← mul_assoc,← S.grow hk hr.ne] at h₂
  apply h₂.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr,gt_mem_nhds hk] with t h₃ h₄
  exact S.grow h₄ h₃.ne

theorem at_first : Rate S.a S.G (-S.g 0) := by
  simpa only [sub_self] using S.actual (le_refl S.a) S.L.au

theorem at_second : Rate S.b S.G (-S.g S.B) :=
  S.actual S.bp.le (S.L.bu S.mark)

end Site

end
end SPR.N9.Billing

