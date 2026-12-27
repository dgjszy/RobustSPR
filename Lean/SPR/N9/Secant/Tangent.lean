import SPR.N9.Secant.Core

/-!
# An endpoint square and a finite upper bound for the tilt
-/

namespace SPR.N9.Secant

noncomputable section

namespace Low

variable (L : Low) {x y : ℝ}

def W := (1 - L.s) / (1 - L.c)
def Z := (1 - L.P) / (1 - L.c)

def floor := (1 - L.r) * L.Z + L.W * ((1 - L.r) * (1 - L.Z) + L.r * (1 - L.c) * L.Z)

theorem co : 0 < 1 - L.c := sub_pos.mpr L.ci
theorem wp : 0 < L.W := div_pos (sub_pos.mpr L.si) L.co
theorem wz : L.W < L.Z := div_lt_div_of_pos_right (sub_lt_sub_left L.ps _) L.co
theorem zp : 0 < L.Z := L.wp.trans L.wz
theorem zu : L.Z < 1 := (div_lt_one L.co).mpr (sub_lt_sub_left L.cp _)

theorem edge : max ((1 - L.r) * L.Z) ((1 - L.r) * L.W) < L.floor := by
  have h := sub_pos.mpr L.ri
  rw [max_eq_left (mul_le_mul_of_nonneg_left L.wz.le h.le),floor]
  exact lt_add_of_pos_right _ (mul_pos L.wp
    (add_pos (mul_pos h (sub_pos.mpr L.zu)) (mul_pos (mul_pos L.rp L.co) L.zp)))

theorem formula : L.floor = 1 - (L.quad + L.cubic * L.tilt 1 1) := by
  have h₁ : L.W * (1 - L.c) = 1 - L.s := div_mul_cancel₀ _ L.co.ne'
  have h₂ : L.Z * (1 - L.c) = 1 - L.P := div_mul_cancel₀ _ L.co.ne'
  have h₃ : L.tilt 1 1 * ((1 - L.c) * (1 - L.c)) = 2 - L.c := by
    rw [tilt,mul_one,mul_one,div_mul_cancel₀ _ (mul_pos L.co L.co).ne']
    ring
  unfold floor
  apply mul_right_cancel₀ (mul_pos L.co L.co).ne'
  have hw : L.W * L.Z * ((1 - L.c) * (1 - L.c)) = (1 - L.s) * (1 - L.P) := by
    rw [mul_mul_mul_comm,h₁,h₂]
  rw [sub_mul 1 (L.quad + _),add_mul L.quad,mul_assoc L.cubic,h₃]
  unfold quad cubic
  linear_combination (1 - L.r) * (1 - L.c) * h₂ + (1 - L.r) * (1 - L.c) * h₁ +
    (L.r * (1 - L.c) - (1 - L.r)) * hw

theorem tilt_le (hx : 0 < x) (hy : 0 < y) (hu : x ≤ 1) (hv : y ≤ 1) :
    L.tilt x y ≤ L.tilt 1 1 := by
  rw [L.split_tilt hx hy hu hv,L.split_tilt one_pos one_pos le_rfl le_rfl,mul_one]
  have hh := sub_le_sub_left (mul_le_of_le_one_right L.c0.le hu) 1
  have hk := sub_le_sub_left (mul_le_of_le_one_right L.c0.le hv) 1
  apply add_le_add
  · exact (div_le_div_of_nonneg_right hu (L.co.le.trans hh)).trans
      (div_le_div_of_nonneg_left zero_le_one L.co hh)
  have hp := mul_le_mul hh hk L.co.le (L.co.le.trans hh)
  have hd := mul_pos L.co L.co
  exact (div_le_div_of_nonneg_right hv (hd.le.trans hp)).trans
    (div_le_div_of_nonneg_left zero_le_one hd hp)

theorem tangent (hx : 0 < x) (h : x < y) (hu : y ≤ 1) :
    L.floor < cut x y (L.core x) (L.core y) := by
  have hy := hx.trans h
  have hp : 0 < L.tilt 1 1 := by
    rw [L.split_tilt one_pos one_pos le_rfl le_rfl,mul_one]
    exact add_pos (div_pos one_pos L.co) (div_pos one_pos (mul_pos L.co L.co))
  have ha := mul_le_mul_of_nonneg_left (L.tilt_le hx hy (h.le.trans hu) hu) L.kp.le
  have he := mul_le_mul_of_nonneg_left ha (mul_pos hx hy).le
  have hi := mul_lt_of_lt_one_left (add_pos L.qp (mul_pos L.kp hp))
    ((mul_lt_mul_of_pos_right h hy).trans_le (mul_le_of_le_one_right hy.le hu |>.trans hu))
  rw [L.formula]
  linarith only [hi,he,L.core_cut hx h hu]

end Low
end
end SPR.N9.Secant

