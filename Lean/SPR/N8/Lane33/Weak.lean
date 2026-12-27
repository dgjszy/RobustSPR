import SPR.N8.Lane33.Cancel

/-!
# A weaker linear comparison for the two unbounded charts
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene

variable {B : Scene} {g : ℝ} (H : B.Valid) (C : B.Clash g)

include H C

theorem right_bound : 1 / B.n + g * B.j < B.S g := by
  have h₁ := strict H C
  have h : B.Z g < B.I g := by
    linarith only [h₁, jp H C, Real.sqrt_nonneg (B.J g * B.Z g)]
  rw [I, Z, lt_div_iff₀ (add_pos H.dp C.gp)] at h
  have h₃ := mul_lt_of_lt_one_right (mul_pos C.rp H.lp)
    (sub_lt_self (1 : ℝ) (div_pos C.gp H.Up))
  have h₄ : B.j * B.L * (B.D + g) < B.R g * B.L := by
    have e := mul_lt_mul_of_pos_left (lt_add_of_pos_right B.L C.gp) H.jp
    exact (mul_lt_mul_of_pos_right e (add_pos H.dp C.gp)).trans (h.trans h₃)
  have h₅ : B.j * (B.D + g) < B.R g := by
    apply lt_of_mul_lt_mul_right _ H.lp.le
    linarith only [h₄]
  linarith only [h₅, H.balance C.gp]

theorem boundJ : (1 / B.n + g * B.j) * g / B.t < B.J g := by
  apply div_lt_div_of_pos_right _ H.tp
  exact (mul_lt_mul_of_pos_right (right_bound H C) C.gp).trans
    (lt_mul_of_one_lt_right (mul_pos C.sp C.gp)
      (lt_add_of_pos_right _ (div_pos H.lp H.Up)))

theorem cross_lower : g * B.j < Real.sqrt (B.J g * B.Z g) := by
  apply Real.lt_sqrt_of_sq_lt
  have h₀ := H.jp
  have hg := C.gp
  have h : g * B.j * g < B.J g * B.t := by
    apply (mul_lt_mul_of_pos_right (lt_add_of_pos_left _ (one_div_pos.mpr H.np)) hg).trans
    exact (div_lt_iff₀ H.tp).mp (boundJ H C)
  have h₁ : B.t < B.L + g := by unfold L; linarith only [H.dp, hg]
  have h₂ := h.trans (mul_lt_mul_of_pos_left h₁ (jp H C))
  rw [Z]
  linarith only [mul_lt_mul_of_pos_right h₂ h₀]

theorem weak :
    g * (1 + B.L / B.U) / (B.n * B.t) + B.j * (B.L + g + 2 * g) < B.I g := by
  have h₀ : 1 / B.n < B.S g :=
    (lt_add_of_pos_right _ (mul_pos C.gp H.jp)).trans (right_bound H C)
  have h₁ := mul_lt_mul_of_pos_right h₀ C.gp
  have h₂ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h₁
    (add_pos one_pos (div_pos H.lp H.Up))) H.tp
  have h₃ : g * (1 + B.L / B.U) / (B.n * B.t) < B.J g := by
    rw [J]
    exact lt_of_eq_of_lt (by ring) h₂
  have h₄ := strict H C
  have h₅ := cross_lower H C
  rw [Z] at h₄ h₅
  linarith only [h₃, h₄, h₅]

end Scene

end
end SPR.N8.Lane33
