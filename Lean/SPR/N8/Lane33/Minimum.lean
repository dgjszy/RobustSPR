import SPR.N8.Lane33.Prices

/-!
# A common positive slope at the endpoint of the long interval
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene

variable (B : Scene)

def first := B.n
def second := (B.n + B.s) / (1 + B.m - B.s)
def a := B.n ^ 2 + (B.n + 1) * B.m
def b := B.n + B.n * B.m + B.m ^ 2
def minimum := min B.first B.second
def farDen := B.f + (B.n ^ 2 - 1) * B.m
def common := B.n * B.f / B.farDen

namespace Valid

variable {B} (H : B.Valid)

include H

theorem sn : B.s * (B.n + B.m) = B.m := div_mul_cancel₀ _ (add_pos H.np H.mp).ne'

theorem sp : 0 < B.s := div_pos H.mp (add_pos H.np H.mp)

theorem sm : B.s < B.m := (div_lt_iff₀ (add_pos H.np H.mp)).mpr
  (lt_mul_of_one_lt_right H.mp (H.n1.trans (lt_add_of_pos_right _ H.mp)))

theorem s2 : B.s * (2 + B.z) < 1 := by
  have e := H.sn
  unfold n at e
  linarith only [e, H.m1, mul_pos (sub_pos.mpr H.m1)
    (sub_pos.mpr (H.sm.trans H.m1))]

theorem half : B.s < 1 / 2 := by linarith only [H.s2, mul_pos H.sp H.zp]

theorem s1 : 0 < 1 - B.s := by linarith only [H.half]
theorem mp' : 0 < 1 + B.m - B.s := by linarith only [H.sm]
theorem bpos : 0 < B.b :=
  add_pos (add_pos H.np (mul_pos H.np H.mp)) (sq_pos_of_pos H.mp)

theorem eq_second : B.second = B.a / B.b := by
  have hm := H.mp
  have hn := H.np
  have hp := H.bpos
  rw [second, div_eq_div_iff H.mp'.ne' hp.ne']
  unfold a b s
  field_simp
  ring

theorem ratio : B.second = (B.n + B.s) * (1 - B.s) / (1 + B.s * (B.z + B.s - 1)) := by
  have he : (1 + B.m - B.s) * (1 - B.s) = 1 + B.s * (B.z + B.s - 1) := by
    have h := H.sn
    unfold n at h
    linarith only [h]
  rw [← he, mul_div_mul_right _ _ H.s1.ne']
  rfl

theorem smaller (h : 1 ≤ B.z + B.s) : B.minimum = B.second := by
  apply min_eq_right
  rw [first, second, div_le_iff₀ H.mp']
  have h₁ : 1 < B.z + B.m := h.trans_lt (add_lt_add_right H.sm _)
  have h₂ := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le H.n1.le h₁.le) H.sp.le
  have e := congrArg (fun a => B.n * a) H.sn
  dsimp only at e
  rw [show B.z = B.n - 1 by unfold n; ring] at h₂
  linarith only [e, h₂]

theorem minPos : 0 < B.minimum :=
  lt_min H.np (div_pos (add_pos H.np H.sp) H.mp')

omit H in
theorem price_eq : B.price = B.C / (B.z * B.δ) * B.minimum := rfl

theorem before (he : B.z + B.s ≤ 1) : 2 * B.z ≤ B.minimum := by
  have h₁ : B.z < 1 := by linarith only [he, H.sp]
  refine le_min (by unfold first n; linarith only [h₁]) ?_
  rw [second, le_div_iff₀ H.mp']
  have h₂ : 2 * B.z * (1 + B.m - B.s) * (1 - B.s) ≤ 2 * B.z := by
    have h := H.sn
    unfold n at h
    have h' : (1 + B.m - B.s) * (1 - B.s) ≤ 1 := by
      linarith only [h, mul_nonpos_of_nonneg_of_nonpos H.sp.le (sub_nonpos.mpr he)]
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by have := H.zp; positivity) h'
  apply le_of_mul_le_mul_right _ H.s1
  unfold n
  linarith only [h₂, mul_nonneg (sub_nonneg.mpr he) (add_pos one_pos H.sp).le]

end Valid
end Scene

end
end SPR.N8.Lane33
