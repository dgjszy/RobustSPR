import SPR.N5.Proper.LastBounds

/-!
# Returning to physical root ratios

The change of variables d = x / z gives one affine difference in 1 / θ.
It is the difference of two coefficients of the last contact quadratic.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

variable (K : Frame)

/-- Relative spacing of the two highest even roots. -/
def d : ℝ := K.x / K.z

theorem dp : K.d ≤ K.p := by
  rw [d, div_le_iff₀ K.zz, K.fixed]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right K.ha K.xx.le

theorem dpos : 0 < K.d := div_pos K.xx K.zz

theorem order : K.p * (1 - K.d) ≤ (1 - K.p) * K.x := by
  unfold d
  have hz := K.zz
  field_simp
  linarith only [congrArg (fun y : ℝ ↦ y * (1 + K.x)) K.fixed,
    mul_le_mul_of_nonneg_right K.even K.xx.le]

theorem upper : 1 / K.θ ≤ K.c + K.x / (K.x - K.d) := by
  have hz := K.zz
  have hL := sub_pos.mpr K.z1
  have h₁ : K.x / (K.x - K.d) = K.z / (K.z - 1) := by
    have hx := K.xx
    have hxd := sub_pos.mpr (K.dp.trans_lt K.xp)
    rw [div_eq_div_iff hxd.ne' hL.ne']
    unfold d
    field_simp
  have h₂ : (K.q - 1) / K.B ≤ K.c * K.z := by
    rw [div_le_iff₀ K.bb]
    linarith only [K.last]
  rw [h₁, θ, one_div, inv_div, div_le_iff₀ hL]
  linarith only [h₂, div_mul_cancel₀ K.z hL.ne']

/-- The two scaled coefficients of the contact quadratic. -/
def T : ℝ := (K.x - K.p * K.d) * (K.R + 1 - K.A)

def Z : ℝ := (K.x - K.p * K.d) * K.R / K.A

theorem coef : K.A * K.d = K.p := by
  rw [d, ← mul_div_assoc, div_eq_iff K.zz.ne']
  exact K.fixed.symm

theorem dist : K.d * (K.z - K.p) = K.x - K.p * K.d := by
  unfold d
  linarith only [div_mul_cancel₀ K.x K.zz.ne']

set_option maxHeartbeats 1300000 in
-- Clear all rational expressions in the change of units at once.
theorem difference :
    K.θ * Last.diff K.p K.d K.x K.c (1 / K.θ) = K.T - K.Z := by
  have hp := K.hp
  have hd := K.dpos
  have hx := K.xx
  have h₁ := sub_pos.mpr (K.dp.trans_lt K.pl)
  have h₂ := sub_pos.mpr (K.dp.trans_lt K.xp)
  have ht := K.weight
  have h₃ : K.A = K.p / K.d := (eq_div_iff hd.ne').mpr K.coef
  have h₄ : K.z = K.x / K.d := by
    rw [eq_div_iff hd.ne', mul_comm, d, div_mul_cancel₀ _ K.zz.ne']
  have h₅ : 0 < K.x / K.d - K.x := by rw [← h₄]; exact sub_pos.mpr K.xz
  have h₆ : 0 < K.x / K.d - 1 := by rw [← h₄]; exact sub_pos.mpr K.z1
  have h₇ : 0 < K.x / K.d - K.p := by rw [← h₄]; exact sub_pos.mpr K.zp
  have h₈ : 0 < K.x - K.p * K.d := K.dist ▸ mul_pos hd (sub_pos.mpr K.zp)
  have h₉ : 0 < K.x - K.x * K.d := by linarith only [mul_pos hx h₁]
  unfold Last.diff T Z R h
  rw [h₃, h₄]
  field_simp
  ring

end
end SPR.N5.Proper.Frame
