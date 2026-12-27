import SPR.N9.Jump.Chart

/-!
# Positive scales in the bounded coordinates
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

theorem eJ_eq : P.eJ = P.extraL * P.H₀ := by
  rw [extraL,H₀,eJ]
  have ht : P.h₀ * P.b₀ - 2 * P.jd * P.b₀ + P.jb * P.jd * P.jd =
      1 - P.jd + P.jb * P.jd := by unfold h₀ b₀; ring
  rw [← ht]
  linear_combination (2 - P.b) * P.b₀ * P.h₀_eq - P.jd * P.b₀_eq

theorem lJ_eq : P.lJ = (P.b + P.extraL) * P.H₀ := by
  rw [lJ,P.eJ_eq,← P.b₀_eq,H₀]
  ring

theorem zJ_eq : P.ZJ = (P.p - P.extraL) * P.jw * P.H₀ := by
  rw [ZJ,P.eJ_eq,sub_mul,P.jw_eq]
  ring

theorem uJ_eq : P.UJ = (2 * P.p + P.b) * P.jw ^ 2 * P.H₀ := by
  rw [UJ,← P.b₀_eq,H₀]
  linear_combination -2 * P.jw * P.h₀ * P.b₀ * P.jw_eq

theorem z₂_eq : P.z₂ * P.UJ = P.ZJ := by
  have hh : 0 < 2 * P.p + P.b := add_pos (mul_pos (by norm_num) P.pp) P.bp
  rw [z₂,firstZ,P.uJ_eq,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hh.ne',P.zJ_eq]
  linear_combination ((P.p - P.extraL) * P.jw * P.H₀) * P.jw_eq

theorem yJ_eq : P.Y * P.t₀ = P.jt * P.h₀ * P.ρ ^ 2 := by
  rw [P.gain_eq,div_mul_eq_mul_div,div_eq_iff P.hp.ne']
  linear_combination P.ρ ^ 2 * P.t₀_eq - P.jt * P.ρ ^ 2 * P.h₀_eq

theorem gain_q :
    Jump.q P.jd P.jb P.jt P.ρ P.jw =
    (P.gainNeed P.extraL - P.Y * P.gainBase) * (P.jw ^ 2 * P.H₀ * P.t₀) := by
  norm_num only [Jump.q,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat]
  change (8 + 19 * P.jw) * P.ZJ * P.t₀ -
    P.ρ ^ 2 * P.jt * P.h₀ ^ 2 * (2 * P.b₀ + P.jb * P.jd * P.jw) * (12 + 6 * P.jw) = _
  have he : 2 * P.b₀ + P.jb * P.jd * P.jw = (2 * P.p + P.b) * P.jw * P.b₀ := by
    rw [← P.b₀_eq]
    linear_combination -2 * P.b₀ * P.jw_eq
  rw [he,P.zJ_eq,show 8 + 19 * P.jw = (8 * P.p + 19) * P.jw by
    linarith only [P.jw_eq], show 12 + 6 * P.jw = (12 * P.p + 6) * P.jw by
    linarith only [P.jw_eq],gainNeed,gainBase,H₀]
  linear_combination
    ((12 * P.p + 6) * (2 * P.p + P.b) * P.jw ^ 2 * P.h₀ * P.b₀) * P.yJ_eq
end
end SPR.N9.Plane.Data
