import SPR.N9.SingleWindow.Unit

/-!
# A movable frequency and a fixed late contact in one diagram
-/
noncomputable section
namespace SPR.N9.SingleWindow
open SingleScale Twelve SPR.N8
variable (C : Pole44.Chart) (hs : C.row = 6)
include hs

theorem from_weak {y : ℝ} (hy : C.s < y) (hi : y < C.i) :
    (readout C).amount (rel C y) <
      (readout C).μ * ((rel C y - (readout C).η) - (1 - (readout C).η) * (readout C).refund (rel C y)) := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  let D := C.capture hs L
  let R := (readout C).refund (rel C y)
  have hw := sub_pos.mpr (C.ηb.trans (C.bc.trans C.cw))
  have he : burden D y + D.g * (C.w - C.η) * pot D C.w / pot D y < D.g * (y - C.η) :=
    weak C hs L hy hi
  have hv : R < pot D C.w / pot D y := refund_lt C hs L (C.ws.trans hy) hi
  have hk : burden D y < D.g * ((y - C.η) - (C.w - C.η) * R) := by
    rw [div_eq_mul_inv] at hv he
    linarith only [he,mul_lt_mul_of_pos_left hv (mul_pos D.gp hw)]
  have hz := (inner D h hy hi).trans (mul_lt_mul_of_pos_left hk (mass_pos D))
  have hl : rate D y < D.mass * ((y - C.η) - (C.w - C.η) * R) := by
    apply (mul_lt_mul_iff_right₀ D.gp).mp
    linarith only [hz]
  rw [amount_eq C hs L,mass_eq]
  change rate D y / (C.w - C.τ) < D.mass * ((rel C y - rel C C.η) - (1 - rel C C.η) * R)
  rw [← fourth C,diff,diff,div_mul_eq_mul_div,← sub_div,← mul_div_assoc]
  exact div_lt_div_of_pos_right hl (sub_pos.mpr C.τw)

theorem window :
    let t := readout C
    ∀ z : ℝ, t.s < z → z < t.i →
      t.amount z < t.μ * ((z - t.η) - (1 - t.η) * t.refund z) := by
  intro t z hz hi
  let y := C.τ + (C.w - C.τ) * z
  have he : rel C y = z := by
    have hp := sub_pos.mpr C.τw
    rw [rel,div_eq_iff hp.ne']
    unfold y
    ring
  have h₁ : C.s < y := (rel_mono C).lt_iff_lt.mp (hz.trans_eq he.symm)
  have h₂ : y < C.i := (rel_mono C).lt_iff_lt.mp (he.trans_lt hi)
  rw [← he]
  exact from_weak C hs h₁ h₂

theorem late :
    let t := readout C
    t.amount t.x * (t.Z / t.M) < t.μ * (t.x - t.η) := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  change (readout C).amount (rel C C.x)*_ < (readout C).μ * (rel C C.x - rel C C.η)
  rw [amount_eq C hs L,Z_eq,M_eq,mass_eq,diff,div_mul_eq_mul_div,← mul_div_assoc (OuterOdds.mass C)]
  exact div_lt_div_of_pos_right (cost_x _ h) (sub_pos.mpr C.τw)

end SPR.N9.SingleWindow
end
