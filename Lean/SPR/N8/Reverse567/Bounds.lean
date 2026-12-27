import SPR.N8.Reverse567.Pivot
import SPR.N8.Reverse567.Corner
import SPR.N8.Reverse567.Strict

/-!
# A homogeneous third-row bound on the strict branch
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

theorem firstPart (B : Frame) :
    B.α / B.a * ((B.b - B.r) / B.b) <
      B.μ * (1 - B.α / B.s) * (B.s - B.r) / (B.s - B.z) := by
  have h₁ : (B.b-B.r)/B.b < (B.s-B.r)/B.s := by
    rw [div_lt_div_iff₀ B.bp B.sp]
    linarith only [mul_pos B.rp (sub_pos.mpr B.bs)]
  have h₂ := mul_lt_mul_of_pos (div_lt_div_of_pos_left B.αp B.zp B.za)
    h₁ (div_pos B.αp B.ap) (div_pos (sub_pos.mpr B.rs) B.sp)
  apply h₂.trans_eq
  have h_0 := B.zp
  have h_1 := B.sp
  have dzs := sub_pos.mpr B.zs
  have dαs := sub_pos.mpr B.αs
  unfold μ
  field_simp

include H

set_option maxHeartbeats 800000 in
-- The last estimate clears the five positive ratio denominators together.
/-- The final inequality of (264), before scaling c−r to one. -/
theorem Data.bBound (hh : B.price B.s < B.G) (hu : 1 < B.U B.u)
    (hl : B.c - B.r < B.s - B.c) :
    (B.s - B.z) * (B.s - B.c) * (B.s - B.c - (B.c - B.r)) <
      3 * (B.s - B.r) * B.μ * (B.s - B.a - (B.c - B.r)) * (B.c - B.r) := by
  have h₀ := H.third hh
  rw [mul_assoc _ ((B.s-B.b)/(B.i-B.b)) (B.i/B.π)] at h₀
  have h₁ := B.firstPart
  have h₂ := middlePart hu hl
  have h₃ := lastPart hu
  have h₄ : 3*(B.Y-B.π) < 3*((B.ξ-B.r)/(B.s-B.c)*(B.Y-B.s)) :=
    mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr B.sY)).mp (rootPart hu)) (by norm_num)
  have hp := B.priced
  have hm := B.mu0
  have hr := sub_pos.mpr (B.ra.trans B.aξ)
  have hl' := sub_pos.mpr hl
  have ht : 0 < B.s-B.a-(B.c-B.r) := by linarith only [B.ac,hl]
  have dzs := sub_pos.mpr B.zs
  have dcs := sub_pos.mpr B.cs
  have dsY := sub_pos.mpr B.sY
  have drb := sub_pos.mpr B.rb
  have dab := sub_pos.mpr B.ab
  have dcb := sub_pos.mpr B.cb
  have drc := sub_pos.mpr B.rc
  have drs := sub_pos.mpr B.rs
  have h_0 := B.ap
  have h_1 := B.bp
  have h_2 := B.αp
  have he := mul_lt_mul_of_pos (mul_lt_mul_of_pos
    (mul_lt_mul_of_pos h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)) h₄ (by
      have hbs := sub_pos.mpr B.bs
      have hbi := sub_pos.mpr B.bi
      have hi := B.ip
      have hπ := B.πp
      positivity) (by positivity)
  replace he := h₀.trans he
  generalize 1-B.α/B.s = M at hp he
  field_simp at he
  linarith only [he]

end Frame

end
end SPR.N8.Reverse567
